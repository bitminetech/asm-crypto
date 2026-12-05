import Proofs.BlsFpPow.X86PublicControl

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect localAccesses execute_append execute_live_before)
open Crypto.Kzg.FrInverse.X86_64 (tableLoad tableOperand load_effect)
open Crypto.X25519.Invert.X86_64 (shiftByCL shift_data)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

private def digitLoadPrefix : List Instr := [move .rcx .r12, selectLimb, tableLoad]
private def digitTail : List Instr := [move .rcx .r12, scaleIndex, shiftByCL, sealDigit]

private theorem digit_load_prefix_pc (s : Cpu) (live : s.ms = none) :
    (execute digitLoadPrefix s).rip = s.rip + 12#64 := by
  let moved := step (move .rcx .r12) s
  let selected := step selectLimb moved
  have movedEffect := move_effect s .rcx .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms movedEffect).trans live
  have sel := select_limb_effect moved movedLive
  change (step tableLoad selected).rip = _
  rw [load_effect _ sel.2.2.2.2.2, sel.2.1, congrArg Cpu.rip movedEffect]
  change s.rip + 3#64 + 4#64 + 5#64 = s.rip + 12#64
  simp only [BitVec.add_assoc]
  rfl

private theorem digit_load_prefix_observe (s : Cpu) (live : s.ms = none) (i : Fin 96)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    publicEvents digitLoadPrefix s =
      [(s.rip, move .rcx .r12, []), (s.rip + 3#64, selectLimb, []),
        (s.rip + 7#64, tableLoad, [⟨false, tableAddress s i.val, 8⟩])] := by
  let moved := step (move .rcx .r12) s
  let selected := step selectLimb moved
  have movedEffect := move_effect s .rcx .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms movedEffect).trans live
  have sel := select_limb_effect moved movedLive
  have atMoved : moved.rip = s.rip + 3#64 := congrArg Cpu.rip movedEffect
  have atSelected : selected.rip = s.rip + 7#64 := by rw [sel.2.1, atMoved, BitVec.add_assoc]; rfl
  have address := load_address i live index
  change tableOperand.addr selected (selected.rip + 5#64) = _ at address
  have access : localAccesses selected tableLoad = some [⟨false, tableAddress s i.val, 8⟩] := by
    change some [(⟨false, tableOperand.addr selected (selected.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
    rw [address]
  change [(s.rip, move .rcx .r12, []), (moved.rip, selectLimb, []),
    (selected.rip, tableLoad, (localAccesses selected tableLoad).getD [])] = _
  rw [atMoved, atSelected, access]
  rfl

private theorem digit_tail_observe (site : DigitSite) (u : Cpu) (live : u.ms = none) :
    publicEvents (digitTail ++ [site.branch]) u =
      [(u.rip, move .rcx .r12, []), (u.rip + 3#64, scaleIndex, []),
        (u.rip + 7#64, shiftByCL, []), (u.rip + 10#64, sealDigit, []),
        (u.rip + 13#64, site.branch, [])] := by
  let moved := step (move .rcx .r12) u
  let scaled := step scaleIndex moved
  let shifted := step shiftByCL scaled
  let sealed := step sealDigit shifted
  have movedEffect := move_effect u .rcx .r12 live
  have movedLive : moved.ms = none := (congrArg Cpu.ms movedEffect).trans live
  have movedPC : moved.rip = u.rip + 3#64 := congrArg Cpu.rip movedEffect
  have scale := scale_effect moved movedLive
  have scaledPC : scaled.rip = u.rip + 7#64 := by
    rw [scale.2.1, movedPC, BitVec.add_assoc]
    rfl
  have shift := shift_data scaled scale.2.2.2.2
  have shiftedPC : shifted.rip = u.rip + 10#64 := by
    rw [shift.2.1, scaledPC, BitVec.add_assoc]
    rfl
  have mask := mask_effect shifted shift.2.2.1
  have sealedPC : sealed.rip = u.rip + 13#64 := by
    rw [mask.2.2.1, shiftedPC, BitVec.add_assoc]
    rfl
  have branch : localAccesses sealed site.branch = some [] := by cases site <;> rfl
  change [(u.rip, move .rcx .r12, []), (moved.rip, scaleIndex, []), (scaled.rip, shiftByCL, []),
    (shifted.rip, sealDigit, []), (sealed.rip, site.branch, (localAccesses sealed site.branch).getD [])] = _
  rw [movedPC, scaledPC, shiftedPC, sealedPC, branch]
  rfl

theorem digit_public (site : DigitSite) {s t : Cpu} (i : Fin 96)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (indexS : s.regs.get .r12 = BitVec.ofNat 64 i.val) (indexT : t.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pc : s.rip = t.rip) (pointer : s.regs.get .rbp = t.regs.get .rbp)
    (afterS : (site.result s).ms = none) (afterT : (site.result t).ms = none) :
    publicEvents site.code s = publicEvents site.code t := by
  have shape : site.code = digitLoadPrefix ++ (digitTail ++ [site.branch]) := rfl
  have prefixSeen : publicEvents digitLoadPrefix s = publicEvents digitLoadPrefix t := by
    rw [digit_load_prefix_observe s liveS i indexS, digit_load_prefix_observe t liveT i indexT, pc, tableAddress,
      tableAddress, pointer]
  have position := (digit_load_prefix_pc s liveS).trans
    ((congrArg (· + 12#64) pc).trans (digit_load_prefix_pc t liveT).symm)
  have tailLive (u : Cpu) (after : (site.result u).ms = none) :
      (execute (digitTail ++ [site.branch]) (execute digitLoadPrefix u)).ms = none := by
    rw [← execute_append, ← shape, DigitSite.code, execute_append]
    exact after
  rw [shape, publicEvents_append digitLoadPrefix (digitTail ++ [site.branch]) s,
    publicEvents_append digitLoadPrefix (digitTail ++ [site.branch]) t, prefixSeen]
  apply congrArg (fun rest => publicEvents digitLoadPrefix t ++ rest)
  have initialS := execute_live_before _ _ (tailLive s afterS)
  have initialT := execute_live_before _ _ (tailLive t afterT)
  rw [digit_tail_observe _ _ initialS, digit_tail_observe _ _ initialT, position]

end Crypto.BlsFpPow.X86_64
