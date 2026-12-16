import Proofs.BlsClearCofactor.RISCVOutcome

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7500000

namespace Crypto.BlsClearCofactor.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)

open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)

variable {scope : BorrowScope} {p : Addr} {P : Addr → Prop}
  {env : MemorySchedule P} {tick : Nat} {m m' : Machine}
  {s t : CPU} {e f : Trace} {base : Addr}

variable {entry u v a b : CPU} {ctx : Ambient scope} {last : Machine}

open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

open Crypto.BlsG2Mul.Standard.RISCV64 (read_view point_view restore_replay)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
variable {other : CPU}

open Crypto.BlsG2MulNegX.RISCV64 (negBase embed_neg embed_fp fp_image_addr)
open Crypto.BlsFp6Mul.RISCV64 (view_mem view_register poly_restore_replay)
open Crypto.BlsG2Neg.RISCV64 (AmbientInvocation clipped ready_call callee_returned native_path
  native_result pointAt_restricted restore_child Executed)

theorem saved_eq : ∀ i : Fin 13, (frameSlot i.val).register = BlsG1Neg.RISCV64.savedReg i := by
  decide +kernel

theorem neg_complete (c : AmbientInvocation base) (w : Start entry c.cpu)
    (address : base = target entry.pc .neg)
    (incl : Included (BlsG2Neg.RISCV64.scope base c.cpu) (scopeAt entry)) :
    ∃ x y z, Completed w .neg (x ++ y ++ z) ∧ Executed (clipped c) x y z := by
  have eq : base = negBase (anchor entry).pc := address.trans (neg_location entry).symm
  clear address
  subst base
  let d := clipped c
  let sc := BlsG2Neg.RISCV64.scope (negBase (anchor entry).pc) c.cpu
  have r := ready_call d
  have finished := callee_returned d r
  obtain ⟨x,y,z,path⟩ := native_path d r finished
  obtain ⟨u,a,uEq,f₁⟩ := poly_restore_replay (scope := sc) path.setup c.cpu rfl
  have atChild : u.pc = BlsG2Neg.RISCV64.calleeBase (negBase (anchor entry).pc) :=
    (congrArg CPU.pc uEq).symm.trans r.pc
  have pcSame := congrArg CPU.pc uEq
  obtain ⟨v,b,vEq,f₂⟩ := restore_child path.child u u uEq
    (fun i => fp_image_addr (b := u) (a := BlsG2Neg.RISCV64.called d.cpu) (show (BlsG2Neg.RISCV64.called d.cpu).pc = u.pc from pcSame) i)
  obtain ⟨t,j,tEq,f₃⟩ := poly_restore_replay (scope := sc) path.suffix v vEq
  have run := ((embed_neg (entry := anchor entry) a).append (embed_fp (entry := anchor entry) atChild b)).append (embed_neg (entry := anchor entry) j)
  have result := native_result d r finished
  rw [tEq] at result

  have full := embed_signed (entry := entry) (childStart := anchor entry) rfl run
  refine ⟨x,y,z,complete_arithmetic w full (incl.permissions path.allowed)
    ⟨result.returns,result.stack,?_⟩ ?_ ?_,path⟩
  · intro i
    rw [saved_eq]
    exact result.saved i
  · change BlsG2Neg.EthLibResult (BlsG2Neg.pointAt c.cpu.mem (c.cpu.reg 10))
      (BlsG2Neg.pointAt t.mem (c.cpu.reg 11))
    simpa only [d,clipped,BlsG2Neg.RISCV64.source,BlsG2Neg.RISCV64.destination,view_mem,view_register,pointAt_restricted]
      using result.ethlib
  · intro p stack writes
    have away : ¬sc.exclusive p := fun u => u.elim writes stack
    exact (f₃ p away).trans ((f₂ p away).trans (f₁ p away))

theorem neg_pair (c d : AmbientInvocation base) (w : Start entry c.cpu) (v : Start other d.cpu)
    (x : base = target entry.pc .neg) (y : base = target other.pc .neg)
    (a : Included (BlsG2Neg.RISCV64.scope base c.cpu) (scopeAt entry))
    (b : Included (BlsG2Neg.RISCV64.scope base d.cpu) (scopeAt other))
    (same : Public .neg c.cpu d.cpu) :
    ∃ e, e.length ≤ bound .neg ∧ Completed w .neg e ∧ Completed v .neg e := by
  obtain ⟨i,j,k,l,r⟩ := neg_complete c w x a
  obtain ⟨u,p,q,f,h⟩ := neg_complete d v y b
  have e : i ++ j ++ k = u ++ p ++ q := BlsG2Neg.RISCV64.same_trace r h
    ⟨same.x,same.y (by decide),same.stack,same.link⟩
  exact ⟨_,r.bound,l,e.symm ▸ f⟩

#print axioms neg_pair
end Crypto.BlsClearCofactor.RISCV64
