open Lean Meta

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot" | .inductInfo _ => "induct"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec"

def hintsStr : ReducibilityHints → String
  | .opaque => "opaque" | .abbrev => "abbrev" | .regular h => s!"regular({h})"

def safetyStr : DefinitionSafety → String
  | .unsafe => "unsafe" | .safe => "safe" | .partial => "partial"

def biStr : BinderInfo → String
  | .default => "d" | .implicit => "i" | .strictImplicit => "si" | .instImplicit => "inst"

def rawStr (s : String) : String :=
  let esc := (((s.replace "\\" "\\\\").replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"
  s!"{esc.length}:{esc}"

def rawNameStr : Name → String
  | .anonymous => "_"
  | .str p s => s!"(ns {rawNameStr p} {rawStr s})"
  | .num p k => s!"(nn {rawNameStr p} {k})"

def rawLevelStr : Level → String
  | .zero => "0"
  | .succ u => s!"(S {rawLevelStr u})"
  | .max u v => s!"(max {rawLevelStr u} {rawLevelStr v})"
  | .imax u v => s!"(imax {rawLevelStr u} {rawLevelStr v})"
  | .param n => s!"(param {rawNameStr n})"
  | .mvar id => s!"(lmv {rawNameStr id.name})"

def rawLevelsStr (us : List Level) : String :=
  "[" ++ ",".intercalate (us.map rawLevelStr) ++ "]"

def rawLevelParamsStr (lps : List Name) : String :=
  "[" ++ ",".intercalate (lps.map rawNameStr) ++ "]"

def rawLitStr : Literal → String
  | .natVal n => s!"(nat {n})"
  | .strVal s => s!"(str {rawStr s})"

partial def rawExprStr : Expr → String
  | .bvar idx => s!"(bv {idx})"
  | .fvar id => s!"(fv {rawNameStr id.name})"
  | .mvar id => s!"(mv {rawNameStr id.name})"
  | .sort u => s!"(sort {rawLevelStr u})"
  | .const n us => s!"(const {rawNameStr n} {rawLevelsStr us})"
  | .app f a => s!"(app {rawExprStr f} {rawExprStr a})"
  | .lam _ t b bi => s!"(lam {biStr bi} {rawExprStr t} {rawExprStr b})"
  | .forallE _ t b bi => s!"(pi {biStr bi} {rawExprStr t} {rawExprStr b})"
  | .letE _ t v b nd => s!"(let {nd} {rawExprStr t} {rawExprStr v} {rawExprStr b})"
  | .lit l => s!"(lit {rawLitStr l})"
  | .mdata _ e => rawExprStr e
  | .proj n i s => s!"(proj {rawNameStr n} {i} {rawExprStr s})"

def isCompilerUnsafeRec (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  match n, ci with
  | .str p "_unsafe_rec", .defnInfo v =>
    v.safety == .partial &&
    match env.constants.map₁.get? p with
    | some (.defnInfo pv) => pv.safety == .safe
    | _ => false
  | _, _ => false

def isForbiddenConst (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  match ci with
  | .axiomInfo _ | .opaqueInfo _ | .quotInfo _ => true
  | .defnInfo v => v.safety != .safe && !isCompilerUnsafeRec env n ci
  | .inductInfo v => v.isUnsafe
  | _ => false

def constSafetyStr : ConstantInfo → String
  | .defnInfo v => safetyStr v.safety
  | .inductInfo v => if v.isUnsafe then "unsafe" else "-"
  | _ => "-"

def flatStr (s : String) : String :=
  ((s.replace "\r" " ").replace "\n" " ").replace "\t" " "

def flat (f : Format) : String :=
  flatStr (f.pretty 1000000)

-- One line per constant declared in the imported module `DUMPMOD` (10 tab-separated columns):
--   name, kind, #levelParams, ppType (pp.all+pp.universes), ppVal (defs only),
--   levelParams (structural), hints (defs only), safety (defs & unsafe inductives),
--   rawType (structural kernel Expr), rawVal (defs only).
-- If the environment variable DUMP_ONLY names a file with one constant name per line, only those constants
-- from DUMPMOD get full type/value rows; every other constant of DUMPMOD — and, when SCAN_PREFIX is set,
-- every constant in any imported module matching SCAN_PREFIX or SCAN_PREFIX ++ "." — still gets a row
-- if it is an axiom/opaque/quot or an unsafe/partial definition/inductive.
#eval show MetaM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `DUMPMOD | throwError "module DUMPMOD not imported"
  let only? : Option (List String) ← do
    match ← IO.getEnv "DUMP_ONLY" with
    | some p => pure (some (((← IO.FS.readFile p).splitOn "\n").filter (· ≠ "")))
    | none => pure none
  let scanPrefix? : Option String ← IO.getEnv "SCAN_PREFIX"
  let modNames := env.header.moduleNames
  let matchesScanPrefix (mIdx : ModuleIdx) : Bool :=
    match scanPrefix? with
    | none => false
    | some pfx =>
      if h : mIdx.toNat < modNames.size then
        let ms := (modNames[mIdx.toNat]'h).toString
        ms == pfx || ms.startsWith (pfx ++ ".")
      else false
  let mut rows : Array String := #[]
  let mut scannedConeConsts : Nat := 0
  for (n, ci) in env.constants.map₁.toList do
    let mIdx? := env.getModuleIdxFor? n
    let inTarget := mIdx? == some idx
    let inCone := match mIdx? with | some mi => matchesScanPrefix mi | none => false
    if inCone then
      scannedConeConsts := scannedConeConsts + 1
    let k := kindOf ci
    if inTarget && only?.all (fun l => l.contains n.toString) then
      let opts := fun (o : Options) => (o.setBool `pp.all true).setBool `pp.universes true
      let ty ← withOptions opts (ppExpr ci.type)
      let ppVa : String ← match ci with
        | .defnInfo v => do pure (flat (← withOptions opts (ppExpr v.value)))
        | _ => pure "-"
      let lp := rawLevelParamsStr ci.levelParams
      let rty := rawExprStr ci.type
      let (rva, hints) := match ci with
        | .defnInfo v => (rawExprStr v.value, hintsStr v.hints)
        | _ => ("-", "-")
      let safety := constSafetyStr ci
      rows := rows.push s!"{n}\t{k}\t{ci.levelParams.length}\t{flat ty}\t{ppVa}\t{lp}\t{hints}\t{safety}\t{rty}\t{rva}"
    else if (inTarget || inCone) && isForbiddenConst env n ci then
      let lp := rawLevelParamsStr ci.levelParams
      let safety := constSafetyStr ci
      rows := rows.push s!"{n}\t{k}\t{ci.levelParams.length}\t\t\t{lp}\t\t{safety}\t\t"
  if let some pfx := scanPrefix? then
    IO.println s!"[DumpBody] scanned {scannedConeConsts} constants across {pfx}.* modules for axiom/opaque/quot/unsafe/partial"
  IO.FS.writeFile "OUTFILE" ("\n".intercalate (rows.qsort (· < ·)).toList ++ "\n")
