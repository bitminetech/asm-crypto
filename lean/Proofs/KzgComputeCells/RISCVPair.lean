import Proofs.KzgComputeCells.RISCVMark
import Proofs.KzgComputeCells.RISCVDecodePair
import Proofs.KzgComputeCells.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64.SailPort

structure Public (s t : CPU) (size : Nat) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  areas : buffers s size = buffers t size
  blob : inputBlob s = inputBlob t

variable {base : Addr} {s t u v : CPU} {size tick : Nat}
    {c : Invocation base s size} {d : Invocation base t size}

theorem Public.stack_eq (h : Public s t size) : localStack s = localStack t :=
  congrArg (· - 112#64) h.stack

theorem adapt_parse {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {events : Trace} {out : CPU} (run : Crypto.Kzg.BlobToPoly.RISCV64.SerialResult (parser h args).borrowed out events) :
    ∃ out last, ParseRun h args env tick board initial events last out := by
  obtain ⟨out,path,bound,result,access⟩ := Crypto.Kzg.BlobToPoly.RISCV64.decode_schedule (parser h args) (parseEnv h args env tick board initial) run
  have route := (args.delegate h.parent)
  refine ⟨out.1,out.2,path,result,bound,?_,?_,?_⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply sail_keeps path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · intro p hit
    exact sail_permissions path.1 (fun op => ⟨.core (.core (.core op)),rfl,rfl⟩)
      (nested_holds env.schedule tick route hit)


theorem parse_pair {h : AtCall c u} {args : ParseArgs base s u size}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {g : AtCall d v} {other : ParseArgs base t v size}
    {alt : Environment base t size} {o : Machine} {bd : ScalarBoard o} {init : StateAgrees o v}
    (same : Crypto.Kzg.BlobToPoly.RISCV64.SamePublic (parser h args).borrowed (parser g other).borrowed) :
    ∃ events left right west east,
      ParseRun h args env tick board initial events west left ∧
      ParseRun g other alt tick bd init events east right := by
  obtain ⟨_,_,es,a,b⟩ := Crypto.Kzg.BlobToPoly.RISCV64.serial_pair same
  obtain ⟨_,_,patha⟩ := adapt_parse (h := h) (args := args) (env := env) (tick := tick) (board := board) (initial := initial) a
  obtain ⟨_,_,pathb⟩ := adapt_parse (h := g) (args := other) (env := alt) (tick := tick) (board := bd) (initial := init) b
  exact ⟨es,_,_,_,_,patha,pathb⟩

#print axioms parse_pair

theorem adapt_coeff {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 4096}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {events : Trace} {out : CPU}  {limit : Nat}
    (path : Crypto.Kzg.EvalToCoeff.RISCV64.Scheduled (coeffCallAt h args canonical) (coeffEnv h args env tick board initial) events out)
    (bound : events.length ≤ limit) :
    ∃ last, CoeffRun h args canonical env tick board initial limit events last out := by
  have route := (args.delegate h.parent)
  obtain ⟨result,access⟩ := path.safe
  obtain ⟨last,indexed,state,system⟩ := Crypto.Kzg.EvalToCoeff.RISCV64.indexed path
  refine ⟨last,indexed,result,bound,?_,?_,?_,state,system⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply transform_keeps path (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · exact fun _ hit => transform_permissions path (nested_holds env.schedule tick route hit)


theorem coeff_pair {h : AtCall c u} {args : CoeffArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 4096}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {g : AtCall d v} {other : CoeffArgs base t v size}
    {valid : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly v) v.mem 4096}
    {alt : Environment base t size} {o : Machine} {bd : ScalarBoard o} {init : StateAgrees o v}
    (same : Crypto.Kzg.EvalToCoeff.RISCV64.PublicCall (coeffCallAt h args canonical) (coeffCallAt g other valid)) :
    ∃ limit events left right west east,
      CoeffRun h args canonical env tick board initial limit events west left ∧
      CoeffRun g other valid alt tick bd init limit events east right := by
  obtain ⟨es,_,_,a,b⟩ := Crypto.Kzg.EvalToCoeff.RISCV64.paired_scheduled (coeffEnv h args env tick board initial) (coeffEnv g other alt tick bd init) same
  obtain ⟨_,patha⟩ := adapt_coeff (h := h) (args := args) (env := env) (tick := tick) (board := board) (initial := initial) (canonical := canonical) a le_rfl
  obtain ⟨_,pathb⟩ := adapt_coeff (h := g) (args := other) (env := alt) (tick := tick) (board := bd) (initial := init) (canonical := valid) b le_rfl
  exact ⟨_, es,_,_,_,_,patha,pathb⟩

#print axioms coeff_pair

theorem adapt_extend {h : AtCall c u} {args : ExtendArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.RISCV64.coeff u) u.mem 4096}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {events : Trace} {out : CPU} {last : Machine} {limit : Nat}
    (done : Crypto.Kzg.ExtendedCells.RISCV64.Checked (extendCallAt h args canonical) (extendEnv h args env tick board initial) limit events last out)
    (result : Crypto.Kzg.ExtendedCells.RISCV64.Result (extendBase base) u out) :
    ExtendRun h args canonical env tick board initial limit events last out := by
  have route := (args.delegate h.parent)
  have access := done.allowed
  have path := done.path
  have bound := done.bound
  refine ⟨done,result,bound,?_,?_,?_,done.state,done.system⟩
  · exact fun e hit a seen => route.widen (access e hit a seen)
  · intro p hit away
    apply history_keeps path (nested_holds env.schedule tick route hit)
    exact fun e he a ha w => away ((access e he a ha).2.1 p w)
  · exact fun _ hit => history_permissions path (nested_holds env.schedule tick route hit)


theorem extend_pair {h : AtCall c u} {args : ExtendArgs base s u size}
    {canonical : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.RISCV64.coeff u) u.mem 4096}
    {env : Environment base s size} {m : Machine} {board : ScalarBoard m} {initial : StateAgrees m u}
    {g : AtCall d v} {other : ExtendArgs base t v size}
    {valid : Crypto.Kzg.Fft.Canonical (Crypto.Kzg.ExtendedCells.RISCV64.coeff v) v.mem 4096}
    {alt : Environment base t size} {o : Machine} {bd : ScalarBoard o} {init : StateAgrees o v}
    (same : Crypto.Kzg.ExtendedCells.RISCV64.PublicCall (extendCallAt h args canonical) (extendCallAt g other valid)) :
    ∃ limit events left right west east,
      ExtendRun h args canonical env tick board initial limit events west left ∧
      ExtendRun g other valid alt tick bd init limit events east right := by
  obtain ⟨_,_,_,_,_,_,⟨p,l⟩,⟨q,r⟩⟩ := Crypto.Kzg.ExtendedCells.RISCV64.entries (extendEnv h args env tick board initial) (extendEnv g other alt tick bd init) same
  obtain ⟨es,_,_,_,_,a,b,x,y,_,_⟩ := Crypto.Kzg.ExtendedCells.RISCV64.complete_pair same p q l r
  have patha := adapt_extend (h := h) (args := args) (env := env) (tick := tick) (board := board) (initial := initial) (canonical := canonical) a x
  have pathb := adapt_extend (h := g) (args := other) (env := alt) (tick := tick) (board := bd) (initial := init) (canonical := valid) b y
  exact ⟨_, es,_,_,_,_,patha,pathb⟩

#print axioms extend_pair

end Crypto.Kzg.ComputeCells.RISCV64
