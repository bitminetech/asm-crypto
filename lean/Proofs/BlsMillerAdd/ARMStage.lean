import Proofs.BlsMillerAdd.ARMOne
import Proofs.BlsMillerAdd.ARMSum

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Layout)

def stagedState (s : State) := afterT (afterOne (afterQ s))

structure StageRights (l : Layout) (s : State) (base : Word) : Prop where
  readQ : ∀ i : Fin 24, s.mem.canRead (l.q + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeQ : ∀ i : Fin 24, s.mem.canWrite (l.work + BitVec.ofNat 64 (8 * i.val)) 8 = true
  fill : FillRights l (afterQ s) base
  readT : ∀ i : Fin 36, (afterOne (afterQ s)).mem.canRead (l.t + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writeT : ∀ i : Fin 36, (afterOne (afterQ s)).mem.canWrite
    (l.work + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem stage_result {base : Word} {l : Layout} {s : State}
    (v : l.Valid) (add : l.addition = true) (p : Pointers l s) (pc : s.pc = base + 252#64)
    (rights : StageRights l s base) :
    Transfers l s.mem (afterQ s).mem (afterOne (afterQ s)).mem (stagedState s).mem ∧
    Pointers l (stagedState s) ∧ (stagedState s).pc = base + 360#64 ∧
    (stagedState s).status = s.status := by
  obtain ⟨q,p1,k1,a⟩ := q_effect v add p rights.readQ rights.writeQ
  have first : (afterQ s).pc = base + 280#64 := by rw [k1,pc,BitVec.add_assoc]; rfl
  obtain ⟨z,p2,k2,b⟩ := one_effect p1 first rights.fill
  obtain ⟨t,p3,k3,c⟩ := t_effect v p2 rights.readT rights.writeT
  refine ⟨⟨q,z,t⟩,p3,?_,c.trans (b.trans a)⟩
  rw [stagedState,k3,k2,BitVec.add_assoc]
  rfl

theorem sum_prepared {base : Word} {entry s : State}
    (v : (locations entry).Valid) (p : Pointers (locations entry) s)
    (pc : s.pc = base + 252#64) (rights : StageRights (locations entry) s base) :
    let t := sumEntry (stagedState s)
    let l := locations entry
    Staged l s.mem t.mem ∧ t.pc = base + BitVec.ofInt 64 Image.arm64G2AddDelta ∧
    t.readReg64 .lr = base + 376#64 ∧ t.status = s.status ∧
    (∀ a, ¬(l.bank .work).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨tx,regs,next,live⟩ := stage_result v rfl p pc rights
  obtain ⟨target,link,_,_,_,mem,run,_⟩ := sum_entry base _ entry regs next
  dsimp only
  rw [mem]
  exact ⟨tx.staged v rfl,target,link,run.trans live,tx.frame v rfl⟩

#print axioms stage_result
#print axioms sum_prepared

end Crypto.BlsMillerAdd.ARM64
