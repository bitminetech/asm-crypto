import Proofs.BlsG2Mul.RISCVStandardLoop
import Proofs.BlsG2Mul.RISCVStandardCapturePublic
import Proofs.BlsG2Mul.RISCVStandardLeavePublic

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open EthLib.Cryptography.Bls (G1 G2)

variable {base : Addr} {c d : Invocation base} {s : CPU}

theorem saved_eq (s : CPU) : saved s = savedArea s := by
  change Crypto.Baseline.Region.mk (saved s).base 112 = _
  rw [saved_base]
  rfl

theorem capture (c : Invocation base) :
    Replay (linkedAt c.cpu) c.cpu
      (observations (span 0 14) c.cpu ++ observations enterPointers (execute (span 0 14) c.cpu)) (captured c.cpu) ∧
    Active c (captured c.cpu) ∧ (captured c.cpu).pc = c.cpu.pc + 70#64 := by
  have grants := write_slice c.writeStack 3200 112 (by decide) (by change _ ≤ 3312; decide)
  change BlsG2Add.RISCV64.WriteWindow (saved c.cpu) c.cpu.mem at grants
  rw [saved_eq] at grants
  obtain ⟨head,ip,sp,res,key,src,inf,mem⟩ := capture_path_exact _ c.placed.main_code c.placed.grants
    (fun i h => grants (8 * i) (by omega) (by change _ ≤ 112; omega))
  have path := embed_main head
  refine ⟨path,⟨(current c).advance path ?_,sp,res,key,src,inf,fun p _ => by rw [mem]⟩,ip⟩
  intro p hp
  have delta := caller_outside_delta _ c.saved_valid p (fun hit => hp (.inr (c.saved_inside p hit)))
  rw [saved_base] at delta
  change 112 ≤ (p - (c.cpu.reg 2 - 112#64)).toNat at delta
  rw [mem]
  exact writeWords_outside _ _ _ 13 p (by change 8 * 13 ≤ (p - (c.cpu.reg 2 - 112#64)).toNat; omega)

def first (s : CPU) := execute initCounter (initializedInfinity (captured s))
def startEvents (s : CPU) :=
  (observations (span 0 14) s ++ observations enterPointers (execute (span 0 14) s)) ++
  (initEvents (captured s) ++ observations initCounter (initializedInfinity (captured s)))

structure Start (c : Invocation base) : Prop where
  path : Replay (linkedAt c.cpu) c.cpu (startEvents c.cpu) (first c.cpu)
  ready : LoopState c (first c.cpu) 256 G1.zero

attribute [local irreducible] captured initializedInfinity execute

theorem start (c : Invocation base) : Start c := by
  obtain ⟨head,active,pc⟩ := capture c
  obtain ⟨copy,a,ip,_,zero,_⟩ := active.initPoint pc
  have step := embed_main (init_counter_replay _ _ a.placed.main_code a.placed.grants ip)
  obtain ⟨ptr,idx,mem,regs⟩ := init_counter_effect (initializedInfinity (captured c.cpu))
  refine ⟨head.append (copy.append step),a.simple step mem regs,?_,idx,?_⟩
  · rw [first,ptr,ip,BitVec.add_assoc]
    rfl
  · rw [first,mem]
    exact zero

theorem start_public (same : Same c.cpu d.cpu) : startEvents c.cpu = startEvents d.cpu := by
  obtain ⟨_,a,ip⟩ := capture c
  obtain ⟨_,b,ptr⟩ := capture d
  exact congrArg₂ (· ++ ·) (capture_public same.pc same.stack)
    (init_phase_public (by rw [ip,ptr,same.pc]) (a.stack_eq b same) (a.inf.trans (same.inf.trans b.inf.symm)))

theorem Active.finish (a : Active c s) (pc : s.pc = c.cpu.pc+230#64) :
    Replay (linkedAt c.cpu) s (observations leave s) (execute leave s) ∧
      ReturnFacts c.cpu (execute leave s) ∧ (execute leave s).reg 10#5 = 0#64 ∧
      (execute leave s).mem = s.mem := by
  have grants := read_slice c.readStack 3200 112 (by decide) (by change _ ≤ 3312; decide)
  change BlsG2Add.RISCV64.ReadWindow (saved c.cpu) c.cpu.mem at grants
  have valid := c.saved_valid
  have slots := a.slots
  rw [saved_eq] at valid slots
  obtain ⟨path,res⟩ := leave_phase _ _ a.placed.main_code a.placed.grants pc valid a.sp c.returnAligned slots (by
    intro i hi
    have ptr : s.reg 2#5 + BitVec.ofNat 64 (576 + 8 * i) = (saved c.cpu).base + BitVec.ofNat 64 (8 * i) := by
      have sp : s.reg 2#5 = work c.cpu := a.sp
      rw [sp,work,saved_base,BitVec.ofNat_add,← BitVec.add_assoc]
      congr 1
      bv_omega
    rw [ptr]
    exact a.grants _ (grants (8 * i) (by omega) (by change _ ≤ 112; omega)))
  exact ⟨embed_main path,res⟩

#print axioms start
#print axioms start_public
#print axioms Active.finish
end Crypto.BlsG2Mul.Standard.RISCV64
