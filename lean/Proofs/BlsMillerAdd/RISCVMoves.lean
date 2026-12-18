import Proofs.BlsMillerAdd.RISCVStage
import Proofs.BlsMillerAdd.RISCVWalk
import Proofs.BlsMiller.RISCVCopyPath

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 900000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.AES128CTR.RISCV64 (DataGrants observations observations_length)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public sizedPhaseChecked publicPath)
open Crypto.BlsG2Double.RISCV64 (aesOps loopEvents loop_count)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Path Context fragment_path read_window write_window
  Moving CopyInput WriteWindow)

theorem moving : Moving transfer :=
  ⟨transfer_correct,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

abbrev Trace := List (List Access)
variable {start other s t : CPU} {l : Layout} {own : Nat}

theorem work_right (c : Context true start l own s) : WriteWindow (l.bank .work) s.mem := by
  have a := c.bounds.space
  exact write_window (a.valid.valid .work) (c.bounds.aligned.bank .work) fun p hit =>
    c.memory.writes p (.inr (.inr (a.toGeometry.work_inside a.toExtents p hit)))

theorem free_public {ops : List Crypto.Poly1305.RISCV64.Op}
    (checked : sizedPhaseChecked 0 [] [] (aesOps ops) = true)
    (straight : publicPath (aesOps ops) = true) (pc : s.pc = t.pc) :
    observations (aesOps ops) s = observations (aesOps ops) t :=
  sized_phase_public checked straight pc (show ∀ r ∈ ([] : List Reg), s.reg r = t.reg r by simp)

structure TReady (start : CPU) (l : Layout) (own : Nat) (s : CPU) : Prop where
  ctx : Context true start l own s
  pointers : Pointers l s
  pc : s.pc = start.pc + BitVec.ofNat 64 264
  dst : s.reg 10 = l.work + 240#64

def qEvents (s : CPU) := observations (aesOps copyQ) s ++ loopEvents copyCycle (execute copyQ s) 24
def tEvents (s : CPU) := observations (aesOps copyT) s ++ loopEvents copyCycle (execute copyT s) 36

theorem q_input (a : Ready start l own s 216) : CopyInput transfer (execute copyQ s) 24 := by
  have b := a.ctx.bounds
  obtain ⟨source,target,sep⟩ := q_regions b.space.valid b.kind
  obtain ⟨x,y,n,m,_⟩ := q_setup a.pointers
  change (execute copyQ s).reg transfer.src = _ at x
  change (execute copyQ s).reg transfer.dst = _ at y
  refine ⟨by decide,by decide,n,by rw [x]; exact source,by rw [y]; exact target,
    by rw [x,y]; exact sep,?_,?_⟩
  · rw [x,m]
    rw [show Crypto.BlsFp12Conjugate.copiedRegion l.q 24 = l.bank .affine by
      simp [Crypto.BlsFp12Conjugate.copiedRegion,Layout.bank,b.kind]]
    exact read_window (b.space.valid.valid .affine) (b.aligned.bank .affine)
      (fun p hit => a.ctx.memory.reads p (.inl (.inr hit)))
  · rw [y,m]
    intro off align fit
    exact work_right a.ctx off align (by
      change off+8 ≤ 192 at fit
      change off+8 ≤ if l.addition then 672 else 768
      rw [b.kind,if_pos rfl]
      omega)

theorem t_input (a : TReady start l own s) : CopyInput transfer (execute copyT s) 36 := by
  have b := a.ctx.bounds
  obtain ⟨source,target,sep⟩ := t_regions b.space.valid
  obtain ⟨x,y,n,m,_⟩ := t_setup a.pointers a.dst
  change (execute copyT s).reg transfer.src = _ at x
  change (execute copyT s).reg transfer.dst = _ at y
  refine ⟨by decide,by decide,n,by rw [x]; exact source,by rw [y]; exact target,
    by rw [x,y]; exact sep,?_,?_⟩
  · rw [x,m]
    exact read_window (b.space.valid.valid .state) (b.aligned.bank .state)
      (fun p hit => a.ctx.memory.reads p (.inr (.inl hit)))
  · rw [y,m]
    exact write_window target (b.aligned.slot .w3) fun p hit =>
      a.ctx.memory.writes p (.inr (.inr (b.space.toGeometry.work_inside b.space.toExtents p
        (staged_inside b.space.valid false p hit))))

theorem q_path (a : Ready start l own s 216) : Path true start s (qEvents s) (afterQ s) := by
  have first := fragment_path (ops := copyQ) a.ctx.placed a.pc exact_fragments.1
    (DataGrants.no_memory _ _ rfl)
  have pc : (execute copyQ s).pc = start.pc + BitVec.ofNat 64 222 := by
    rw [(q_setup a.pointers).2.2.2.2,a.pc,BitVec.add_assoc]
    rfl
  exact first.append (moving.path (q_input a) (first.keeps_placed a.ctx.placed)
    pc exact_fragments.2.1 24 (by decide))

theorem q_public (a : Ready start l own s 216) (b : Ready other l own t 216)
    (pc : start.pc = other.pc) : qEvents s = qEvents t := by
  obtain ⟨x,y,_,_,p⟩ := q_setup a.pointers
  obtain ⟨u,v,_,_,q⟩ := q_setup b.pointers
  have here : s.pc = t.pc := by rw [a.pc,b.pc,pc]
  exact congrArg₂ List.append
    (free_public (ops := copyQ) (by decide +kernel) (by decide +kernel) here)
    (moving.public_trace (q_input a) (q_input b) (by rw [p,q,here])
      (x.trans u.symm) (y.trans v.symm) 24 (by decide))

theorem t_path (a : TReady start l own s) : Path true start s (tEvents s) (afterT s) := by
  have first := fragment_path (ops := copyT) a.ctx.placed a.pc exact_fragments.2.2.2.2.1
    (DataGrants.no_memory _ _ rfl)
  have pc : (execute copyT s).pc = start.pc + BitVec.ofNat 64 274 := by
    rw [(t_setup a.pointers a.dst).2.2.2.2,a.pc,BitVec.add_assoc]
    rfl
  exact first.append (moving.path (t_input a) (first.keeps_placed a.ctx.placed)
    pc exact_fragments.2.2.2.2.2.1 36 (by decide))

theorem t_public (a : TReady start l own s) (b : TReady other l own t)
    (pc : start.pc = other.pc) : tEvents s = tEvents t := by
  obtain ⟨x,y,_,_,p⟩ := t_setup a.pointers a.dst
  obtain ⟨u,v,_,_,q⟩ := t_setup b.pointers b.dst
  have here : s.pc = t.pc := by rw [a.pc,b.pc,pc]
  exact congrArg₂ List.append
    (free_public (ops := copyT) (by decide +kernel) (by decide +kernel) here)
    (moving.public_trace (t_input a) (t_input b) (by rw [p,q,here])
      (x.trans u.symm) (y.trans v.symm) 36 (by decide))

#print axioms moving
#print axioms work_right
#print axioms free_public
#print axioms q_input
#print axioms t_input
#print axioms q_path
#print axioms q_public
#print axioms t_path
#print axioms t_public

end Crypto.BlsMillerAdd.RISCV64
