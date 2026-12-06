import Proofs.KzgShiftVals.X86Resources

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)

theorem power_replay {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 0x5e) (live : s.ms = none)
    (image : loaded x86Instructions base s) (rights : CodeAuthority x86Instructions base authority) :
    LinkedReplay base authority s (wrapperEvents powerOperands s) (powerArguments s) := by
  apply wrapper_fragment (ops := powerOperands) (by decide +kernel) image rights pc (power_fields s live).live
  exact ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

def scaledPrefix (s : Cpu) := step (move .rdi .r13) s
def valueTail : List Instr := [addArray, move .rsi .rdi, ⟨.lea .q .rdx {base := some .rsp}, 4⟩]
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

end Crypto.Kzg.ShiftVals.X86_64
