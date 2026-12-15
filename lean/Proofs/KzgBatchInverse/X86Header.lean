import Proofs.KzgBatchInverse.X86InversePair
import Proofs.KzgBatchInverse.X86Fragments

namespace Crypto.Kzg.BatchInverse.X86_64.Inversion
open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse.Qualified (x86Prefix)
open Crypto.Kzg.FrPow.X86_64 (Wrapper decodeChunk)
open Crypto.Kzg.FrPow.X86_64.Inverse
open Crypto.X86_64 (platformState Event)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

set_option maxHeartbeats 2200000
set_option maxRecDepth 24000

def PureStep (i : Instr) : Prop :=
  ∀ (s : Cpu), s.ms = none → (step i s).mem = s.mem ∧
    (∀ m, step i {s with mem := m} = {step i s with mem := m}) ∧ platformState (step i s) = platformState s

def header (base : Val) : Family Unit where
  bytes _ := x86Prefix
  address _ := base
  decoder _ := decodeChunk
  form _ := PureStep
  observes _ _ _ := some []
  observes_overlay _ _ _ _ := rfl
  memory_effect := by
    intro _ i h s m data live _ _
    exact ⟨.none,fun _ hit => hit.elim,(h s live).1,(h s live).2.1 m⟩
  platform := fun {_ _} h s live => (h s live).2.2

private theorem movePure : PureStep moveResult := by
  intro s live
  rw [Crypto.Kzg.FrPow.X86_64.Inverse.move_effect s live]
  exact ⟨rfl,fun m => Crypto.Kzg.FrPow.X86_64.Inverse.move_effect {s with mem := m} live,rfl⟩

private theorem locatePure : PureStep setExponent := by
  intro s live
  simp [setExponent,step,Cpu.stopped,live,Op.lockIllegal,Ea.offset,Cpu.setReg,Cpu.setRip,platformState]

private theorem jumpPure : PureStep transfer := by
  intro s live
  simp [transfer,step,Cpu.stopped,live,Cpu.halt,Cpu.setRip,Cpu.setRipChecked,platformState]
  all_goals split <;> simp [platformState]

private theorem one {base : Val} (c : Call base) {s t : Cpu} {i : Instr} {off : Nat}
    (parsed : Crypto.X86_64.FieldReplay.decodeAt decodeChunk x86Prefix off = some i)
    (fits : off + i.len ≤ 15) (pc : s.rip = base + BitVec.ofNat 64 off)
    (live : s.ms = none) (mem : s.mem = c.cpu.mem) (form : PureStep i) (effect : step i s = t) :
    LinkedReplay (header base) c.child.authority s [(s.rip,i,[])] t := by
  subst t
  have code : loaded x86Prefix base s := by
    unfold loaded
    rw [mem]
    exact c.code
  have site := fetch_loaded code pc (by omega) parsed
  refine LinkedReplay.step (family := header base) (r := ()) live site form rfl ⟨?_,?_⟩ (.nil _)
  · intro p h
    obtain ⟨j,hj,rfl⟩ := h
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    change j < i.len at hj
    exact c.codeAccess _ (by omega)
  · intro a h
    contradiction

theorem replay {base : Val} (c : Call base) :
    LinkedReplay (header base) c.child.authority c.cpu (prefixEvents base) c.child.cpu := by
  have live : c.cpu.ms = none := (congrArg Cpu.ms c.childCPU).symm.trans c.child.live
  have target : canonical (powerBase base) = true := by
    have h := (c.child.codeAccess .power 0 (by decide +kernel)).1
    simpa [Wrapper.address] using h
  have a := one c (s := c.cpu) (off := 0) (i := moveResult) (by decide +kernel) (by decide) (by simpa using c.pc)
    live rfl movePure (Crypto.Kzg.FrPow.X86_64.Inverse.move_effect _ live)
  have b := one c (s := Crypto.Kzg.FrPow.X86_64.Inverse.moved c.cpu) (off := 3) (i := setExponent) (by decide +kernel) (by decide)
    (by change c.cpu.rip + 3#64 = _; rw [c.pc]) live rfl locatePure (Crypto.Kzg.FrPow.X86_64.Inverse.locate_effect base _ c.pc live)
  have d := one c (s := Crypto.Kzg.FrPow.X86_64.Inverse.located base c.cpu) (off := 10) (i := transfer) (by decide +kernel) (by decide) rfl
    live rfl jumpPure (Crypto.Kzg.FrPow.X86_64.Inverse.transfer_effect base _ live target)
  rw [c.childCPU]
  simpa only [prefixEvents,Crypto.Kzg.FrPow.X86_64.Inverse.moved,Crypto.Kzg.FrPow.X86_64.Inverse.located,c.pc,List.cons_append,List.nil_append] using a.append (b.append d)

end Crypto.Kzg.BatchInverse.X86_64.Inversion
