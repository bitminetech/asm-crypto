import Proofs.BlsMillerDouble.RISCVCopy
import Proofs.BlsMillerDouble.RISCVWalk
import Proofs.BlsMiller.RISCVCopyPath

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3100000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (DataGrants observations observations_length)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsG2Double.RISCV64 (aesOps loopEvents loop_count)
open Crypto.BlsG2Add.RISCV64 (execute_keeps_reg loop_keeps_reg)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Path fragment_path read_window write_window Moving CopyInput)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def zEvents (s : CPU) :=
  observations (aesOps copyArgs) s ++ loopEvents copyCycle (execute copyArgs s) 12

theorem z_moving : Moving transfer :=
  ⟨transfer_correct,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

variable {start s t : CPU} {l : Layout} {own : Nat}

theorem z_input (a : Ready start l own s 484) : CopyInput transfer (execute copyArgs s) 12 := by
  have b := a.ctx.bounds
  obtain ⟨source,target,sep⟩ := copy_regions b.space.valid b.kind
  obtain ⟨x,y,n,m,_⟩ := copy_setup a.pointers
  have src : l.fits .w7 := by
    change 672 + 96 ≤ if l.addition then 672 else 768
    rw [b.kind]
    decide
  have dst : l.fits .z := by change 192 + 96 ≤ 288; decide
  refine ⟨by decide,by decide,n,by rw [x]; exact source,by rw [y]; exact target,
    by rw [x,y]; exact sep,?_,?_⟩
  · rw [x,m]
    exact read_window (Layout.slot_valid b.space.valid src) (b.aligned.slot .w7)
      (a.ctx.memory.read_slot src (by decide))
  · rw [y,m]
    exact write_window (Layout.slot_valid b.space.valid dst) (b.aligned.slot .z)
      (a.ctx.memory.write_slot dst (by decide))

theorem z_path (a : Ready start l own s 484) : Path false start s (zEvents s) (copiedZ s) := by
  have first := fragment_path (ops := copyArgs) a.ctx.placed a.pc exact_fragments.2.2.2.2.1
    (DataGrants.no_memory _ _ rfl)
  have pc : (execute copyArgs s).pc = start.pc + BitVec.ofNat 64 494 := by
    rw [(copy_setup a.pointers).2.2.2.2.1,a.pc,BitVec.add_assoc]
    rfl
  exact first.append (z_moving.path (z_input a) (first.keeps_placed a.ctx.placed)
    pc exact_fragments.2.2.2.2.2.1 12 (by decide))

def zSafe (r : Reg) : Bool :=
  (aesOps copyArgs).all (fun op => op.registerTarget != some r) &&
  (aesOps copyCycle).all (fun op => op.registerTarget != some r)

theorem z_keep (s : CPU) (r : Reg) (h : zSafe r = true) : (copiedZ s).reg r = s.reg r := by
  simp only [zSafe,Bool.and_eq_true] at h
  exact (loop_keeps_reg _ copyCycle r h.2 12).trans (execute_keeps_reg s copyArgs r h.1)

theorem z_saved (s : CPU) (i : Fin 13) :
    (copiedZ s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register :=
  z_keep _ _ ((show ∀ j : Fin 13, zSafe (frameSlot j.val).register = true by decide +kernel) i)

theorem z_public {other : CPU} (a : Ready start l own s 484) (b : Ready other l own t 484)
    (pc : start.pc = other.pc) : zEvents s = zEvents t := by
  obtain ⟨x,y,_,_,p,_⟩ := copy_setup a.pointers
  obtain ⟨u,v,_,_,q,_⟩ := copy_setup b.pointers
  have here : s.pc = t.pc := by rw [a.pc,b.pc,pc]
  have args : observations (aesOps copyArgs) s = observations (aesOps copyArgs) t :=
    sized_phase_public (show Crypto.P256.ModAdd.RISCV64.sizedPhaseChecked 0 [] [] (aesOps copyArgs) = true by decide +kernel)
      (by decide +kernel) here (show ∀ r ∈ ([] : List Reg), s.reg r = t.reg r by simp)
  exact congrArg₂ List.append args (z_moving.public_trace (z_input a) (z_input b)
    (by rw [p,q,here]) (x.trans u.symm) (y.trans v.symm) 12 (by decide))

theorem z_length (s : CPU) : (zEvents s).length = copyArgs.length + 12 * copyCycle.length := by
  simp only [zEvents,List.length_append,observations_length,loop_count,aesOps,List.length_map]

#print axioms z_moving
#print axioms z_input
#print axioms z_path
#print axioms z_keep
#print axioms z_saved
#print axioms z_public
#print axioms z_length

end Crypto.BlsMillerDouble.RISCV64
