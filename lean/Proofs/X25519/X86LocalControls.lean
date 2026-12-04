import Proofs.X25519.X86CallReplay
import Proofs.X25519.X86FinalSwap

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loaded CodeAuthority localAccesses operation_checked)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Invert.X86_64 (decrement decrement_effect)

theorem main_pure {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu} {off : Nat} {i : Instr}
    (pc : s.rip = base + BitVec.ofNat 64 off) (decoded : decodeAt off = some i)
    (code : loaded instructions base s) (rights : CodeAuthority instructions base a)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j))
    (live : s.ms = none) (form : Crypto.Poly1305.X86_64.LocalForm i) (pure : localAccesses s i = some []) :
    NativeReplay base scope a s [(s.rip, i, [])] (step i s) :=
  main_step pc (site_bound decoded) decoded code held rights live (observed_site pure)
    (local_effect form live pure) (fun _ empty => nomatch empty)

def latchEvents (s : Cpu) : List Event :=
  [(s.rip, decrement, []), (s.rip + 4#64, continueRound, [])]

theorem native_latch {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 799#64) (ready : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s (latchEvents s) (step continueRound (step decrement s)) := by
  let next := step decrement s
  have effect := decrement_effect s ready.live
  have nonwriting : next.mem = s.mem := by
    change (step decrement s).mem = s.mem
    rw [effect]
  have awake : next.ms = none := (congrArg Cpu.ms effect).trans ready.live
  have position : next.rip = base + BitVec.ofNat 64 803 := by
    have h : next.rip = s.rip + 4#64 := congrArg Cpu.rip effect
    rw [h, pc, BitVec.add_assoc]
    rfl
  have image : loaded instructions base next := by
    simpa only [Crypto.Poly1305.X86_64.loaded, nonwriting] using ready.images.top
  have first := main_pure (off := 799) pc latch_decodes.1 ready.images.top ready.images.topRights held ready.live
    (operation_checked rfl) rfl
  have second := main_pure position latch_decodes.2 image ready.images.topRights held awake
    (operation_checked rfl) rfl
  simpa only [latchEvents, show next.rip = _ from congrArg Cpu.rip effect] using first.append second

theorem native_remember {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 303#64) (ready : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s [(s.rip, rememberBit, [])] (step rememberBit s) :=
  main_pure pc remember_bytes ready.images.top ready.images.topRights held ready.live (operation_checked rfl) rfl

def finalMaskEvents (s : Cpu) : List Event :=
  [(s.rip, copyMask, []), (s.rip + 3#64, negateMask, [])]

theorem native_final_mask {base : Val} {scope : BorrowScope} {a : Authority} {s : Cpu}
    (pc : s.rip = base + 809#64) (ready : WorkReady base a s)
    (held : ∀ j < byteLength instructions, scope.protected (base + BitVec.ofNat 64 j)) :
    NativeReplay base scope a s (finalMaskEvents s) (execute finalMask s) := by
  let mid := step copyMask s
  have move : mid = {s with regs := s.regs.set .rbx (s.regs.get .r13), rip := s.rip + 3} := by
    have full (w : Val) : w &&& Size.q.mask = w := BitVec.and_allOnes
    dsimp only [mid]
    simp (config := {decide := true}) [copyMask, Crypto.Poly1305.X86_64.step_mov,
      ready.live, wellFormed2, Operand.isMem, Operand.locked, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, full]
  have atNegate : mid.rip = base + BitVec.ofNat 64 812 := by
    rw [move, show s.rip = _ from pc]
    change base + 809#64 + 3#64 = base + BitVec.ofNat 64 812
    rw [BitVec.add_assoc]
    rfl
  have code : loaded instructions base mid := by rw [move]; exact ready.images.top
  have first := main_pure pc final_mask_bytes.1 ready.images.top ready.images.topRights held ready.live
    (operation_checked rfl) rfl
  have second := main_extra atNegate (by decide) final_mask_bytes.2 code held ready.images.topRights
    ((congrArg Cpu.ms move).trans ready.live) .negate
  simpa only [finalMaskEvents, show mid.rip = s.rip + 3#64 from congrArg Cpu.rip move] using first.append second

end Crypto.X25519.Ladder.X86_64
