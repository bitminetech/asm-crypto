import Proofs.KzgComputeKzgProof.X86OpeningCaller
import Proofs.KzgComputeKzgProof.X86Bridge

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
namespace Crypto.Kzg.ComputeKzgProof.X86_64
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open EthLib.Cryptography.Kzg (TrustedSetup)
open X86 (Cpu Val)

variable {rom : Region → Prop} {profile : Profile} {base : Val} {s u v : Cpu} {size : Nat} {c : Invocation rom profile base s size}

variable {st : TrustedSetup}

structure OpeningRun (e : Opening c st u) (env : Environment c) (tick : Nat) (es : Trace) (v : Cpu) : Prop where
  path : Crypto.Kzg.ProofImpl.X86_64.Scheduled e.caller (e.context env tick) es v
  result : Crypto.Kzg.ProofImpl.X86_64.Outcome (e.caller) v
  allowed : Allowed rom profile base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.rip = u.mem.readSize .q (u.regs.get .rsp)
  outputs : OutputSame c u → OutputSame c v
  value : Computed (buffers s size) st (source s) (inputZ s) (Crypto.X86_64.byteView v.mem)

theorem opening_adapt (e : Opening c st u) (env : Environment c) (tick : Nat) (es : Trace) (v : Cpu)
    (path : Crypto.Kzg.ProofImpl.X86_64.Scheduled e.caller (e.context env tick) es v) (result : Crypto.Kzg.ProofImpl.X86_64.Outcome (e.caller) v)
    (access : Crypto.Kzg.ProofImpl.X86_64.Allowed ((e.caller).platform.session (e.context env tick)) es) :
    OpeningRun e env tick es v := by
  have keep (p : Address) (hp : (scope rom profile base s size).protected p)
      (off : ¬openingOwned u p) : v.mem.read p = u.mem.read p :=
    result.frame p (opening_covers c u p hp) off
  have intact : Intact c v := by
    constructor
    · intro p hit
      exact (keep p (.inl hit) (fun w => c.mapping.apart p hit (e.route.exclusive p w))).trans
        (e.before.shared p hit)
    · intro p hit
      have inside := saves_inside c p hit
      have stk := c.local_inside p inside
      refine (keep p (.inr (.inl stk)) ?_).trans (e.before.saved p hit)
      rintro (stack|work)
      · exact opening_separate e.call p ⟨stack,inside⟩
      · rw [opening_request e.args] at work
        exact c.mapping.stackStorage p ⟨stk,e.call.ready.opening_writes p work⟩
  have idle : Idle c v := by
    exact ⟨intact⟩
  have updates : OutputSame c u → OutputSame c v := by
    intro old p hit
    have held : (scope rom profile base s size).protected p := .inr (.inr (.inr hit))
    refine (keep p held ?_).trans (old p hit)
    rintro (stack|work)
    · have st := opening_inside e.call p stack
      exact hit.elim (fun out => c.mapping.stackOutput p ⟨st,out⟩)
        (fun ans => c.mapping.stackAnswer p ⟨st,ans⟩)
    · rw [opening_request e.args] at work
      have wr := e.call.ready.opening_writes p work
      exact hit.elim (fun out => e.call.ready.outputScratch p ⟨out,wr⟩)
        (fun ans => e.call.ready.answerScratch p ⟨ans,wr⟩)
  have value : (Crypto.Kzg.ProofImpl.X86_64.request u).Result st (Crypto.X86_64.byteView u.mem) (Crypto.X86_64.byteView v.mem) := result.output
  rw [opening_request e.args] at value
  have succeeded := computed e.call.ready e.parsed e.scalar value
  refine ⟨path,result,fun i hi => e.route.widen (access i hi),idle,?_,result.pc,updates,succeeded⟩
  refine ⟨?_,result.live,result.platform⟩
  have st : v.regs.get .rsp = u.regs.get .rsp + 8#64 := result.stack
  rw [st,e.call.stack,localStack]
  bv_kernel

#print axioms opening_adapt

end Crypto.Kzg.ComputeKzgProof.X86_64
