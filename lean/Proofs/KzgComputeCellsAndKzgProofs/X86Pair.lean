import Proofs.KzgComputeCellsAndKzgProofs.X86Mark
import Proofs.KzgComputeCells.X86DecodePair
import Proofs.KzgComputeCellsAndKzgProofs.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
open Crypto.Kzg.ComputeCells.X86_64 (linked_keeps transform_keeps)

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

structure Public (s t : Cpu) (size : Nat) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  areas : buffers s size = buffers t size
  blob : Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64.blob s = Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64.blob t

variable {profile : Profile} {base : Val} {s t u v : Cpu} {size tick : Nat}
    {c : Invocation rom profile base s size} {d : Invocation rom profile base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 64#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment c}
    {events : Trace} {out : Cpu} (run : Crypto.Kzg.BlobToPoly.X86_64.SerialResult (physicalParser h args).borrowed out events) :
    ∃ out, ParseRun h args env tick events out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.X86_64.decode_schedule (physicalParser h args) (parseEnv h args env tick) run
  have route := (args.delegate (rom := rom) (profile := profile) h.parent)
  refine ⟨out,path,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply linked_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment c}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment d}
    (same : Crypto.Kzg.BlobToPoly.X86_64.SamePublic (physicalParser h args).borrowed (physicalParser g other).borrowed) :
    ∃ events left right,
      ParseRun h args env tick events left ∧
      ParseRun g other alt tick events right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.X86_64.serial_pair same
  obtain ⟨_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) a
  obtain ⟨_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) b
  exact ⟨es,_,_,patha,pathb⟩

#print axioms parse_pair

theorem adapt_coeff {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096}
    {env : Environment c}
    {events : Trace} {out : Cpu}  {limit : Nat}
    (path : Crypto.Kzg.EvalToCoeff.X86_64.Scheduled (coeffCallAt h args canonical) (coeffEnv h args canonical env tick) events out)
    (bound : events.length ≤ limit) :
    CoeffRun h args canonical env tick limit events out := by
  have route := (args.delegate (rom := rom) (profile := profile) h.parent)
  obtain ⟨result,access⟩ := path.safe
  refine ⟨path,result,bound,?_,?_⟩
  · exact fun e hit => route.widen (access e hit)
  · intro p hit away
    apply transform_keeps path (nested_holds env tick route hit)
    exact fun e he w => away ((access e he).2.1 p w)


theorem coeff_pair {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 4096}
    {env : Environment c}
    {g : AtCall d v} {other : CoeffArgs base t v size}
    {valid : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly v) (Crypto.X86_64.byteView v.mem) 4096}
    {alt : Environment d}
    (same : Crypto.Kzg.EvalToCoeff.X86_64.PublicCall (coeffCallAt h args canonical) (coeffCallAt g other valid)) :
    ∃ limit events left right,
      CoeffRun h args canonical env tick limit events left ∧
      CoeffRun g other valid alt tick limit events right := by
  obtain ⟨es,_,_,a,b⟩ := Crypto.Kzg.EvalToCoeff.X86_64.paired_scheduled (coeffEnv h args canonical env tick) (coeffEnv g other valid alt tick) same
  have patha := adapt_coeff (h := h) (args := args) (env := env) (tick := tick) (canonical := canonical) a le_rfl
  have pathb := adapt_coeff (h := g) (args := other) (env := alt) (tick := tick) (canonical := valid) b le_rfl
  exact ⟨_, es,_,_,patha,pathb⟩

#print axioms coeff_pair


end Crypto.Kzg.ComputeCellsAndKzgProofs.X86_64
