import Proofs.BlsG1InSubgroup.RISCVScalarFixed

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.BlsG1Mul.Standard.RISCV64
  (Image ImageGrants imagesAt EntryChildCode DoubleCode AddCode activeStack doubleAnchor addAnchor
    doubleBase addBase prepared double_placement add_placement)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase Crypto.BlsG1Mul.Standard.RISCV64.chosen

namespace ScalarDouble

open Crypto.BlsG1Double.Standard.RISCV64 (poolRegion extent Placed)

theorem transport {s t : CPU} (pc : t.pc = s.pc) (sp : t.reg 2#5 = s.reg 2#5)
    (cells : ∀ op, RegionCells (poolRegion s op) s t)
    (placed : Placed t t) (old : DoubleCode s) :
    DoubleCode t := by
  have pool op : poolRegion t op = poolRegion s op := by cases op <;> simp [poolRegion,pc]
  have code r : extent t r = extent s r := by
    cases r <;> simp [extent,Crypto.BlsG1Double.Standard.RISCV64.Image.addr,pc]
  have stack : activeStack t = activeStack s := by simp [activeStack,sp]
  refine ⟨placed,fun op => (pool op).symm ▸ old.poolValid op,
    fun r => (code r).symm ▸ old.codeValid r,fun op => stack.symm ▸ (pool op).symm ▸ old.stackPool op,
    fun r => stack.symm ▸ (code r).symm ▸ old.stackCode r, ?_,?_,?_⟩
  · intro op
    rw [pool op]
    exact (cells op).window (old.poolValid op) (old.readPool op)
  · intro op
    rw [pool op, (cells op).limbs (old.poolValid op) (by cases op <;> simp [poolRegion])]
    exact old.modulusMatches op
  · rw [pool .mul]
    exact ((cells .mul).word (old.poolValid .mul) 48 (by simp [poolRegion])).trans old.inverseMatches

end ScalarDouble

namespace ScalarAdd

open Crypto.BlsG1Add.Standard.RISCV64 (poolRegion oneRegion extent Placed)

theorem transport {s t : CPU} (pc : t.pc = s.pc) (stack : activeStack t = activeStack s)
    (cells : ∀ op, RegionCells (poolRegion s op) s t)
    (one : RegionCells (oneRegion s) s t)
    (placed : Placed t t) (old : AddCode s) :
    AddCode t := by
  have pool op : poolRegion t op = poolRegion s op := by cases op <;> simp [poolRegion,pc]
  have oneEq : oneRegion t = oneRegion s := by simp [oneRegion,pc]
  have code r : extent t r = extent s r := by
    cases r <;> simp [extent,Crypto.BlsG1Add.Standard.RISCV64.Image.addr,pc]
  refine ⟨placed,fun op => (pool op).symm ▸ old.poolValid op,oneEq.symm ▸ old.oneValid,
    fun r => (code r).symm ▸ old.codeValid r,fun op => stack.symm ▸ (pool op).symm ▸ old.stackPool op,
    stack.symm ▸ oneEq.symm ▸ old.stackOne,
    fun r => stack.symm ▸ (code r).symm ▸ old.stackCode r, ?_,?_,?_,?_,?_⟩
  · intro op
    rw [pool op]
    exact (cells op).window (old.poolValid op) (old.readPool op)
  · rw [oneEq]
    exact one.window old.oneValid old.readOne
  · rw [oneEq, one.limbs old.oneValid (by simp [oneRegion])]
    exact old.oneMatches
  · intro op
    rw [pool op, (cells op).limbs (old.poolValid op) (by cases op <;> simp [poolRegion])]
    exact old.modulusMatches op
  · rw [pool .mul]
    exact ((cells .mul).word (old.poolValid .mul) 48 (by simp [poolRegion])).trans old.inverseMatches

end ScalarAdd

private theorem prepared_double_placement (t : CPU)
    (loaded : Loaded (imagesAt t) t.mem) (grants : ImageGrants t t) :
    Crypto.BlsG1Double.Standard.RISCV64.Placed (doubleAnchor t (prepared t)) (doubleAnchor t (prepared t)) := by
  apply double_placement t _ rfl
  · exact loaded
  · exact ⟨grants.executable,grants.even⟩

private theorem prepared_add_placement (t : CPU)
    (loaded : Loaded (imagesAt t) t.mem) (grants : ImageGrants t t) :
    Crypto.BlsG1Add.Standard.RISCV64.Placed (addAnchor t (prepared t)) (addAnchor t (prepared t)) := by
  let a := addAnchor t (prepared t)
  have aLoaded : Loaded (imagesAt t) a.mem := by
    rw [Crypto.BlsG1Mul.Standard.RISCV64.add_anchor_mem]
    exact loaded
  have aGrants : ImageGrants t a := by
    refine ⟨?_, grants.even⟩
    intro r
    rw [Crypto.BlsG1Mul.Standard.RISCV64.add_anchor_mem]
    exact grants.executable r
  exact add_placement t a rfl aLoaded aGrants

private theorem anchored_double_code {s t : CPU} (pc : t.pc = s.pc) (sp : t.reg 2#5 = s.reg 2#5)
    (cells : ∀ a, scalarFixed s a → t.mem.cells a = s.mem.cells a)
    (loaded : Loaded (imagesAt t) t.mem) (grants : ImageGrants t t) (old : EntryChildCode s) :
    DoubleCode (doubleAnchor t (prepared t)) := by
  apply ScalarDouble.transport (s := doubleAnchor s (prepared s))
  · simp [doubleAnchor,pc]
  · change (prepared t).reg 2#5 = (prepared s).reg 2#5
    simp [prepared,Crypto.RISCV64.reg_put,sp]
  · intro op a held
    have same := cells a (.inr (.inr (.inl ⟨op,held⟩)))
    rw [Crypto.BlsG1Mul.Standard.RISCV64.double_anchor_mem,
      Crypto.BlsG1Mul.Standard.RISCV64.double_anchor_mem]
    exact same
  · exact prepared_double_placement t loaded grants
  · exact old.double

private theorem scalar_add_pool_cells {s t : CPU} (cells : ∀ a, scalarFixed s a → t.mem.cells a = s.mem.cells a)
    (op : Crypto.BlsG1Double.Operation) :
    RegionCells (Crypto.BlsG1Add.Standard.RISCV64.poolRegion (addAnchor s (prepared s)) op)
      (addAnchor s (prepared s)) (addAnchor t (prepared t)) := by
  intro a held
  change t.mem.cells a = s.mem.cells a
  exact cells a (.inr (.inr (.inr (.inl ⟨op,held⟩))))

private theorem scalar_add_one_cells {s t : CPU} (cells : ∀ a, scalarFixed s a → t.mem.cells a = s.mem.cells a) :
    RegionCells (Crypto.BlsG1Add.Standard.RISCV64.oneRegion (addAnchor s (prepared s)))
      (addAnchor s (prepared s)) (addAnchor t (prepared t)) := by
  intro a held
  change t.mem.cells a = s.mem.cells a
  exact cells a (.inr (.inr (.inr (.inr held))))

private theorem anchored_add_pc (s t : CPU) (pc : t.pc = s.pc) :
    (addAnchor t (prepared t)).pc = (addAnchor s (prepared s)).pc :=
  congrArg addBase pc

private theorem preparation_sp (s : CPU) : (prepared s).reg 2#5 = s.reg 2#5 - 544#64 := by
  unfold prepared
  simp [Crypto.RISCV64.reg_put]

private theorem anchored_add_stack (s t : CPU) (sp : t.reg 2#5 = s.reg 2#5) :
    activeStack (addAnchor t (prepared t)) = activeStack (addAnchor s (prepared s)) := by
  have same : (prepared t).reg 2#5 = (prepared s).reg 2#5 :=
    (preparation_sp t).trans ((congrArg (· - 544#64) sp).trans (preparation_sp s).symm)
  rw [Crypto.BlsG1Mul.Standard.RISCV64.add_anchor_stack,
    Crypto.BlsG1Mul.Standard.RISCV64.add_anchor_stack]
  unfold activeStack
  rw [same]

private theorem anchored_add_code {s t : CPU} (pc : t.pc = s.pc) (sp : t.reg 2#5 = s.reg 2#5)
    (cells : ∀ a, scalarFixed s a → t.mem.cells a = s.mem.cells a)
    (loaded : Loaded (imagesAt t) t.mem) (grants : ImageGrants t t) (old : EntryChildCode s) :
    AddCode (addAnchor t (prepared t)) :=
  @ScalarAdd.transport (addAnchor s (prepared s)) (addAnchor t (prepared t))
    (anchored_add_pc s t pc) (anchored_add_stack s t sp)
    (@scalar_add_pool_cells s t cells) (@scalar_add_one_cells s t cells)
    (prepared_add_placement t loaded grants) (EntryChildCode.add old)

theorem fixed_children {s t : CPU} (pc : t.pc = s.pc) (sp : t.reg 2#5 = s.reg 2#5)
    (cells : ∀ a, scalarFixed s a → t.mem.cells a = s.mem.cells a)
    (loaded : Loaded (imagesAt t) t.mem) (grants : ImageGrants t t) (old : EntryChildCode s) :
    EntryChildCode t := by
  let sd := doubleAnchor s (prepared s)
  let td := doubleAnchor t (prepared t)
  let sa := addAnchor s (prepared s)
  let ta := addAnchor t (prepared t)
  have dpc : td.pc = sd.pc := by simp [td,sd,doubleAnchor,pc]
  have apc : ta.pc = sa.pc := by simp [ta,sa,addAnchor,pc]
  refine ⟨anchored_double_code pc sp cells loaded grants old, anchored_add_code pc sp cells loaded grants old, ?_,?_,?_⟩
  · intro op
    have pool : Crypto.BlsG1Double.Standard.RISCV64.poolRegion td op =
        Crypto.BlsG1Double.Standard.RISCV64.poolRegion sd op := by
      cases op <;> simp [Crypto.BlsG1Double.Standard.RISCV64.poolRegion,dpc]
    change (Crypto.BlsG1Mul.Standard.RISCV64.savedArea t).Disjoint
      (Crypto.BlsG1Double.Standard.RISCV64.poolRegion td op)
    rw [pool]
    simpa [Crypto.BlsG1Mul.Standard.RISCV64.savedArea,sp] using old.doubleSavedPool op
  · intro op
    have pool : Crypto.BlsG1Add.Standard.RISCV64.poolRegion ta op =
        Crypto.BlsG1Add.Standard.RISCV64.poolRegion sa op := by
      cases op <;> simp [Crypto.BlsG1Add.Standard.RISCV64.poolRegion,apc]
    change (Crypto.BlsG1Mul.Standard.RISCV64.savedArea t).Disjoint
      (Crypto.BlsG1Add.Standard.RISCV64.poolRegion ta op)
    rw [pool]
    simpa [Crypto.BlsG1Mul.Standard.RISCV64.savedArea,sp] using old.addSavedPool op
  · have one : Crypto.BlsG1Add.Standard.RISCV64.oneRegion ta =
        Crypto.BlsG1Add.Standard.RISCV64.oneRegion sa := by simp [Crypto.BlsG1Add.Standard.RISCV64.oneRegion,apc]
    change (Crypto.BlsG1Mul.Standard.RISCV64.savedArea t).Disjoint
      (Crypto.BlsG1Add.Standard.RISCV64.oneRegion ta)
    rw [one]
    simpa [Crypto.BlsG1Mul.Standard.RISCV64.savedArea,sp] using old.addSavedOne

#print axioms fixed_children

end Crypto.BlsG1InSubgroup.RISCV64
