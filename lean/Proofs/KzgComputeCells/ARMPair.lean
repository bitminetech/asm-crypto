import Proofs.KzgComputeCells.ARMMark
import Proofs.KzgComputeCells.ARMDecodePair
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

structure Public (s t : State) (size : Nat) : Prop where
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  areas : buffers s size = buffers t size
  blob : inputBlob s = inputBlob t

variable {base : Word} {s t u v : State} {size tick : Nat}
    {c : Invocation base s size} {d : Invocation base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 96#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment base s size}
    {events : Trace} {out : State} (run : Crypto.Kzg.BlobToPoly.ARM64.SerialResult (parser h args).borrowed out events) :
    ∃ out, ParseRun h args env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.ARM64.decode_schedule (parser h args) (parseEnv h args env tick) run
  have route := (args.delegate h.parent)
  refine ⟨out,path,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => linked_permissions path (nested_holds env tick route hit)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment base s size}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment base t size}
    (same : Crypto.Kzg.BlobToPoly.ARM64.SamePublic (parser h args).borrowed (parser g other).borrowed) :
    ∃ events left right,
      ParseRun h args env tick events left ∧
      ParseRun g other alt tick events right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.ARM64.serial_pair same
  obtain ⟨_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) a
  obtain ⟨_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) b
  exact ⟨es,_,_,patha,pathb⟩

#print axioms parse_pair

theorem adapt_coeff {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096}
    {env : Environment base s size} {fpcr : BitVec 32}
    {events : Trace} {out : State} {inner : Trace} {limit : Nat}
    (path : Crypto.Kzg.EvalToCoeff.ARM64.Scheduled (coeffCallAt h args canonical) (coeffEnv h args canonical env tick fpcr) inner events out)
    (bound : events.length ≤ limit) :
    CoeffRun h args canonical env tick fpcr limit events inner out := by
  have route := (args.delegate h.parent)
  obtain ⟨_,result,access⟩ := path.safe
  refine ⟨path,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply transform_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => transform_permissions path (nested_holds env tick route hit)


theorem coeff_pair {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 4096}
    {env : Environment base s size} {fpcr : BitVec 32}
    {g : AtCall d v} {other : CoeffArgs base t v size}
    {valid : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly v) v.mem 4096}
    {alt : Environment base t size} {fp : BitVec 32}
    (same : Crypto.Kzg.EvalToCoeff.ARM64.PublicCall (coeffCallAt h args canonical) (coeffCallAt g other valid)) :
    ∃ limit events left right inner,
      CoeffRun h args canonical env tick fpcr limit events inner left ∧
      CoeffRun g other valid alt tick fp limit events inner right := by
  obtain ⟨es,_,_,inner,a,b⟩ := Crypto.Kzg.EvalToCoeff.ARM64.paired_scheduled (coeffEnv h args canonical env tick fpcr) (coeffEnv g other valid alt tick fp) same
  have patha := adapt_coeff (h := h) (args := args) (env := env) (tick := tick) (canonical := canonical) (fpcr := fpcr) a le_rfl
  have pathb := adapt_coeff (h := g) (args := other) (env := alt) (tick := tick) (canonical := valid) (fpcr := fp) b le_rfl
  exact ⟨_, es,_,_,inner,patha,pathb⟩

#print axioms coeff_pair

theorem adapt_extend {h : AtCall c u} {args : ExtendArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff u) u.mem 4096}
    {env : Environment base s size} {fpcr : BitVec 32}
    {events : Trace} {out : State}  {limit : Nat}
    (done : Crypto.Kzg.ExtendedCells.ARM64.Checked (extendCallAt h args canonical) (extendEnv h args canonical env tick fpcr) limit events out)
    (result : Crypto.Kzg.ExtendedCells.ARM64.Result (extendBase base) u out) :
    ExtendRun h args canonical env tick fpcr limit events out := by
  have route := (args.delegate h.parent)
  have access := done.allowed
  have path := done.path
  have bound := done.bound
  refine ⟨done,result,bound,?_,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply history_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)
  · exact fun _ hit => history_permissions path (nested_holds env tick route hit)


theorem extend_pair {h : AtCall c u} {args : ExtendArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff u) u.mem 4096}
    {env : Environment base s size} {fpcr : BitVec 32}
    {g : AtCall d v} {other : ExtendArgs base t v size}
    {valid : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.ARM64.coeff v) v.mem 4096}
    {alt : Environment base t size} {fp : BitVec 32}
    (same : Crypto.Kzg.ExtendedCells.ARM64.PublicCall (extendCallAt h args canonical) (extendCallAt g other valid)) :
    ∃ limit events left right,
      ExtendRun h args canonical env tick fpcr limit events left ∧
      ExtendRun g other valid alt tick fp limit events right := by
  obtain ⟨_,_,_,_,⟨p,l⟩,⟨q,r⟩⟩ := Crypto.Kzg.ExtendedCells.ARM64.entries (extendEnv h args canonical env tick fpcr) (extendEnv g other valid alt tick fp) same
  obtain ⟨es,_,_,a,b,x,y,_,_⟩ := Crypto.Kzg.ExtendedCells.ARM64.complete_pair same p q l r
  have patha := adapt_extend (h := h) (args := args) (env := env) (tick := tick) (canonical := canonical) (fpcr := fpcr) a x
  have pathb := adapt_extend (h := g) (args := other) (env := alt) (tick := tick) (canonical := valid) (fpcr := fp) b y
  exact ⟨_, es,_,_,patha,pathb⟩

#print axioms extend_pair

end Crypto.Kzg.ComputeCells.ARM64
