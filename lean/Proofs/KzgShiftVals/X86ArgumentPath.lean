import Proofs.KzgShiftVals.X86Resources

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)

theorem power_replay {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 0x7f) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority) :
    LinkedReplay base authority s (wrapperEvents powerOperands s) (powerArguments s) := by
  apply wrapper_fragment (ops := powerOperands) (by decide +kernel) image rights pc (power_fields s live).live
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def scaledPrefix (s : Cpu) := step (move .rdi .r13) s
def valueTail : List Instr := [addArray, ⟨.lea .q .rsi {base := some .rsp}, 4⟩, ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩]
def valueEvents (s : Cpu) : List Event :=
  (wrapperEvents [move .rdi .r13] s ++ [((scaledPrefix s).rip, scaleIndex, [])]) ++
    wrapperEvents valueTail (step scaleIndex (scaledPrefix s))

theorem value_replay {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 0x48) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority) :
    LinkedReplay base authority s (valueEvents s) (valueArguments s) := by
  let head := move .rdi .r13
  let movedState := step head s
  let scaled := step scaleIndex movedState
  let tail := valueTail
  have start := move_effect s .rdi .r13 live
  have movedStateLive : movedState.ms = none := (congrArg Cpu.ms start).trans live
  have path := wrapper_fragment (ops := [head]) (by decide +kernel) image rights pc movedStateLive
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  have movedStatePC : movedState.rip = base + BitVec.ofNat 64 0x4b := by
    have h : movedState.rip = s.rip + 3#64 := congrArg Cpu.rip start
    rw [h, pc, BitVec.add_assoc]
    rfl
  have shift := scale_step (path.keeps_code rights image) rights movedStatePC movedStateLive
  have adjusted : LinkedReplay base authority s (wrapperEvents [head] s ++ [(movedState.rip, scaleIndex, [])]) scaled :=
    path.append shift
  have scaledPC : scaled.rip = base + BitVec.ofNat 64 0x4f := by
    have h : scaled.rip = movedState.rip + 4#64 := congrArg Cpu.rip (shift_effect movedState movedStateLive)
    rw [h, movedStatePC, BitVec.add_assoc]
    rfl
  have split : execute tail scaled = valueArguments s := rfl
  have running : (execute tail scaled).ms = none := split.symm ▸ (value_fields s live).live
  have finish := wrapper_fragment (ops := tail) (by decide +kernel) (adjusted.keeps_code rights image)
    rights scaledPC running ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
  exact adjusted.append (split ▸ finish)

def addressed (s : Cpu) := execute valueAddress s

theorem address_fields (s : Cpu) (live : s.ms = none) :
    (addressed s).regs = s.regs.set .rdi ((s.regs.get .r13 <<< 5) + s.regs.get .rbx) ∧
      (addressed s).rip = s.rip + 10#64 ∧ (addressed s).ms = none ∧ (addressed s).mem = s.mem := by
  let a := step (move .rdi .r13) s
  let b := step scaleIndex a
  have aEffect := move_effect s .rdi .r13 live
  have aLive : a.ms = none := (congrArg Cpu.ms aEffect).trans live
  have bEffect := shift_effect a aLive
  have bLive : b.ms = none := (congrArg Cpu.ms bEffect).trans aLive
  change (step addArray b).regs = _ ∧ (step addArray b).rip = _ ∧ (step addArray b).ms = _ ∧ (step addArray b).mem = _
  rw [add_array b bLive, show b = _ from bEffect, show a = _ from aEffect]
  simp [BitVec.add_assoc, live, Regs.set_set_same]

def addressEvents (s : Cpu) : List Event :=
  (wrapperEvents [move .rdi .r13] s ++ [((scaledPrefix s).rip, scaleIndex, [])]) ++
    wrapperEvents [addArray] (step scaleIndex (scaledPrefix s))

theorem address_replay {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 0x60) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority) :
    LinkedReplay base authority s (addressEvents s) (addressed s) := by
  let head := move .rdi .r13
  let a := step head s
  let b := step scaleIndex a
  have first := move_effect s .rdi .r13 live
  have aLive : a.ms = none := (congrArg Cpu.ms first).trans live
  have headPath := wrapper_fragment (ops := [head]) (by decide +kernel) image rights pc aLive
    ⟨⟨[], rfl, by simp⟩, trivial⟩
  have aPC : a.rip = base + BitVec.ofNat 64 0x63 := by
    rw [show a.rip = s.rip + 3#64 from congrArg Cpu.rip first, pc, BitVec.add_assoc]
    rfl
  have shift := wrapper_step (headPath.keeps_code rights image) rights aPC aLive
    (i := scaleIndex) (by decide +kernel) (by decide +kernel) .scale
    (fun _ hit => False.elim (List.not_mem_nil hit))
  have front := headPath.append shift
  have bPC : b.rip = base + BitVec.ofNat 64 0x67 := by
    rw [show b.rip = a.rip + 4#64 from congrArg Cpu.rip (shift_effect a aLive), aPC, BitVec.add_assoc]
    rfl
  have lastLive : (execute [addArray] b).ms = none := (address_fields s live).2.2.1
  exact front.append (wrapper_fragment (ops := [addArray]) (by decide +kernel)
    (front.keeps_code rights image) rights bPC lastLive ⟨⟨[], rfl, by simp⟩, trivial⟩)

end Crypto.Kzg.ShiftVals.X86_64
