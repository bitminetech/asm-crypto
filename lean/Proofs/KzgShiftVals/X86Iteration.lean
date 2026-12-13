import Proofs.KzgShiftVals.X86BranchPath
import Proofs.KzgShiftVals.X86Store

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.Kzg.FrInverse (encodeValue decodeValue encode_decodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

def afterValue (s : Cpu) : Cpu := Site.value.result (tested s)
def afterPower (s : Cpu) : Cpu := Site.power.result (afterValue s)
def nextState (s : Cpu) : Cpu := advanced (afterPower s)

def valueTrace (s : Cpu) : List Event := wrapperEvents testIndex s ++ Site.value.events (tested s)

theorem value_pointer {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (index : s.regs.get .r13 = BitVec.ofNat 64 i) (output : s.regs.get .rbx = c.cpu.regs.get .rdi) :
    Site.value.dest s = (scalarArea c i).base := by
  change (s.regs.get .r13 <<< 5) + s.regs.get .rbx = c.cpu.regs.get .rdi + BitVec.ofNat 64 (32 * i)
  rw [index, output, BitVec.add_comm]
  apply congrArg (c.cpu.regs.get .rdi + ·)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  change ((i % 2 ^ 64) * 32) % 2 ^ 64 = (32 * i) % 2 ^ 64
  rw [Nat.mul_comm 32 i, Nat.mul_mod i 32, Nat.mul_mod (i % 2 ^ 64) 32, Nat.mod_mod]

theorem stack_power_apart {base : Val} (c : Invocation base) :
    (innerStack c.cpu).Disjoint (powerArea c.cpu) := by
  rw [← power_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by decide : 0 + 48 ≤ 48) (by decide : 48 + 32 ≤ 168)

theorem temporary_power_apart {base : Val} (c : Invocation base) :
    (temporaryArea c.cpu).Disjoint (powerArea c.cpu) := by
  rw [← power_slice]
  exact fun p h => Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by decide : 48 + 32 ≤ 80) (by decide : 80 + 32 ≤ 168) p ⟨h.2, h.1⟩

set_option maxRecDepth 16000 in
theorem update_value {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (state : LoopAt c s i) (fit : i < c.n) :
    LinkedReplay base c.authority s (valueTrace s) (afterValue s) ∧
    Effect .value base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) (tested s) (afterValue s)
      (decodeValue (inputResidue c i)) (Fr.powNat (fieldFactor c) i) ∧
    Site.value.dest (tested s) = (scalarArea c i).base := by
  let t := tested s
  obtain ⟨tPC, regs, mem, live⟩ := branch_fields state
  have pc : t.rip = base + BitVec.ofNat 64 Site.value.start := by rw [tPC, if_pos fit]; rfl
  have self (r : GPR) : t.regs.get r = s.regs.get r := congrArg (Regs.get · r) regs
  have stack : t.regs.get .rsp = (powerArea c.cpu).base := (self .rsp).trans state.stack
  have dst : Site.value.dest t = (scalarArea c i).base :=
    value_pointer ((self .r13).trans state.index) ((self .rbx).trans state.values)
  have right : Site.value.right t = (powerArea c.cpu).base := stack
  have a : (⟨Site.value.dest t, 32⟩ : Region) = scalarArea c i :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) dst
  have b : (⟨Site.value.right t, 32⟩ : Region) = powerArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) right
  have out : (innerStack c.cpu).Disjoint (scalarArea c i) :=
    fun p h => c.stackValues p ⟨area_inside c (by decide : 0 + 48 ≤ 168) p h.1, scalar_inside c fit p h.2⟩
  have aValue : (readLimbs t.mem (Site.value.dest t)).value = encodeValue (decodeValue (inputResidue c i)) := by
    rw [dst, mem, state.valuesLeft i (Nat.le_refl _) fit]
    exact (encode_decodeValue (inputResidue c i) (c.valuesCanonical i fit)).symm
  have bValue : (readLimbs t.mem (Site.value.right t)).value = encodeValue (Fr.powNat (fieldFactor c) i) := by
    rw [right, mem]
    exact state.power
  have branch := branch_path state
  have data : MemoryFrame c.cpu.mem t.mem (scope base c.cpu c.n).exclusive := mem.symm ▸ state.memory
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have mulRights : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  obtain ⟨walk, effect⟩ := Site.value.multiply c t pc live stack (branch.keeps_code rights state.wrapper)
    (branch.keeps_code mulRights state.multiply) data (a.symm ▸ scalar_valid c fit) (b.symm ▸ power_valid c)
    (a.symm ▸ out) (b.symm ▸ stack_power_apart c)
    (by rw [a]; exact fun p h => c.stackValues p ⟨temporary_inside c p h.1, scalar_inside c fit p h.2⟩)
    (b.symm ▸ temporary_power_apart c)
    (by rw [a]; exact fun p h => Or.inr (scalar_inside c fit p h))
    (by rw [b]; exact fun p h => Or.inr (Or.inl (power_inside c p h)))
    _ _ aValue bValue
  exact ⟨branch.append walk, effect, dst⟩

def Changed {base : Val} (c : Invocation base) (target : Region) (p : Val) : Prop :=
  CopyFrame (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) target p

theorem spill_inside {base : Val} (c : Invocation base) (p : Val) (inside : (spillArea c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := area_inside c (by decide : 0 + 40 ≤ 168) p inside

theorem link_inside {base : Val} (c : Invocation base) (p : Val) (inside : (innerLink c.cpu).Contains p) :
    (stackArea c.cpu).Contains p := area_inside c (by decide : 40 + 8 ≤ 168) p inside

theorem stack_link_power_apart {base : Val} (c : Invocation base) :
    (innerLink c.cpu).Disjoint (powerArea c.cpu) := by
  rw [← power_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by decide : 40 + 8 ≤ 48) (by decide : 48 + 32 ≤ 168)

theorem spill_power_apart {base : Val} (c : Invocation base) :
    (spillArea c.cpu).Disjoint (powerArea c.cpu) := by
  rw [← power_slice]
  exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by decide : 0 + 40 ≤ 48) (by decide : 48 + 32 ≤ 168)

theorem value_changed {base : Val} {c : Invocation base} {s : Cpu} {i : Nat}
    (state : LoopAt c s i) (effect : Effect .value base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) (tested s) (afterValue s)
      (decodeValue (inputResidue c i)) (Fr.powNat (fieldFactor c) i))
    (destination : Site.value.dest (tested s) = (scalarArea c i).base) :
    MemoryFrame s.mem (afterValue s).mem (Changed c (scalarArea c i)) := by
  have delta := effect.memory
  rw [(branch_fields state).2.2.1,
    show (⟨Site.value.dest (tested s), 32⟩ : Region) = scalarArea c i
      from congrArg (fun p => (⟨p, 32⟩ : Region)) destination] at delta
  exact delta

set_option maxRecDepth 16000 in
theorem update_power {base : Val} {c : Invocation base} {s : Cpu} {i : Nat} (state : LoopAt c s i)
    (fit : i < c.n) (valuePath : LinkedReplay base c.authority s (valueTrace s) (afterValue s))
    (effect : Effect .value base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) (tested s) (afterValue s)
      (decodeValue (inputResidue c i)) (Fr.powNat (fieldFactor c) i))
    (destination : Site.value.dest (tested s) = (scalarArea c i).base) :
    LinkedReplay base c.authority (afterValue s) (Site.power.events (afterValue s)) (afterPower s) ∧
    Effect .power base (spillArea c.cpu) (innerLink c.cpu) (temporaryArea c.cpu) (afterValue s) (afterPower s)
      (Fr.powNat (fieldFactor c) i) (fieldFactor c) ∧
    Site.power.dest (afterValue s) = (powerArea c.cpu).base := by
  let t := afterValue s
  have pc : t.rip = base + BitVec.ofNat 64 Site.power.start := effect.pc
  have same := (branch_fields state).2.1
  have dest : Site.power.dest t = (powerArea c.cpu).base :=
    effect.stack.trans ((congrArg (Regs.get · .rsp) same).trans state.stack)
  have right : Site.power.right t = (factorArea c.cpu).base :=
    (effect.keep .r12 (by decide)).trans ((congrArg (Regs.get · .r12) same).trans state.factor)
  have outRegion : (⟨Site.power.dest t, 32⟩ : Region) = powerArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) dest
  have factorRegion : (⟨Site.power.right t, 32⟩ : Region) = factorArea c.cpu :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) right
  have updated := value_changed state effect destination
  have ambient := state.memory.trans (updated.weaken (fun p h => h.elim
    (fun hp => Or.inl (spill_inside c p hp)) (fun other => other.elim
      (fun hp => Or.inl (link_inside c p hp)) (fun later => later.elim
        (fun hp => Or.inl (temporary_inside c p hp)) (fun hp => Or.inr (scalar_inside c fit p hp))))))
  have value : (readLimbs t.mem (Site.power.dest t)).value = encodeValue (Fr.powNat (fieldFactor c) i) := by
    have back := updated.read_scalar (power_valid c) (by decide : 32 ≤ 32) (fun p h wrote => wrote.elim
      (fun spill => spill_power_apart c p ⟨spill, h⟩) (fun later => later.elim
        (fun link => stack_link_power_apart c p ⟨link, h⟩)
        (fun rest => rest.elim (fun tmp => temporary_power_apart c p ⟨tmp, h⟩)
          (fun out => c.stackValues p ⟨power_inside c p h, scalar_inside c fit p out⟩))))
    rw [dest, back]
    exact state.power
  have factor : factorArea c.cpu ∈ fixedRegions base c.cpu := by simp [fixedRegions]
  have factorValue : (readLimbs t.mem (Site.power.right t)).value = encodeValue (fieldFactor c) := by
    rw [right, ambient.read_scalar (c.fixedValid _ factor) (by decide : 32 ≤ 32) (fixed_untouched c factor)]
    exact (encode_decodeValue _ c.factorCanonical).symm
  have outside : (innerStack c.cpu).Disjoint (factorArea c.cpu) :=
    fun p h => c.stackFixed _ factor p ⟨area_inside c (by decide : 0 + 48 ≤ 168) p h.1, h.2⟩
  have rights : CodeAuthority x86Instructions base c.authority := ⟨c.code.code, c.code.separate⟩
  have mulRights : CodeAuthority Crypto.Kzg.FrMul.x86Instructions (multiplyBase base) c.authority :=
    ⟨c.multiplyCode.code, c.multiplyCode.separate⟩
  obtain ⟨native, actual⟩ := Site.power.multiply c t pc effect.live dest
    (valuePath.keeps_code rights state.wrapper) (valuePath.keeps_code mulRights state.multiply)
    ambient (outRegion.symm ▸ power_valid c) (factorRegion.symm ▸ c.fixedValid _ factor)
    (outRegion.symm ▸ stack_power_apart c) (factorRegion.symm ▸ outside)
    (outRegion.symm ▸ temporary_power_apart c)
    (by rw [factorRegion]; exact fun p h => c.stackFixed _ factor p ⟨temporary_inside c p h.1, h.2⟩)
    (by rw [outRegion]; exact fun p h => Or.inl (power_inside c p h))
    (by rw [factorRegion]; exact fun p h => Or.inl ⟨_, factor, h⟩)
    _ _ value factorValue
  exact ⟨native, actual, dest⟩

end Crypto.Kzg.ShiftVals.X86_64
