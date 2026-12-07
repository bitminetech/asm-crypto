import Proofs.SHA512Final.X86Entry
import Proofs.SHA512Blocks.X86OrdinaryFinalZero

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64 (finalMarked finalSaved zeroPrefix zeroTested finalZeroTest finalZeroByte
  MachineSeedPath)
open Crypto.SHA512Blocks.X86_64.Caller (paddingCount RepairedFinalPath ZeroPadMemory ZeroPlacement zeroPlacement_fromMemory
  finalZero_keepsText)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.X86_64.FieldReplay (loaded)

def first (input : Input) := input.count.toNat % 128 + 1

theorem savedContext (s : Cpu) (live : s.ms = none) :
    (finalSaved s).regs.get .rdi = s.regs.get .rdi := by
  open Crypto.Poly1305.X86_64 in
  rw [show finalSaved s = enteredCaller s 8#64 4 from caller_enter_execution s 8#64 4 live, (entered_caller_state s 8#64 4).2.2.1,
    Regs.get_set_ne _ _ _ _ (by decide)]

set_option maxRecDepth 8192 in
theorem buffer_admitted {base authority s input} (entry : Entry base authority s input) :
    ZeroPadMemory base authority (finalMarked s) (first input) := by
  have mark := opening entry
  have savedPC : (finalSaved s).rip = base + 14#64 := by
    open Crypto.Poly1305.X86_64 in
    rw [show finalSaved s = enteredCaller s 8#64 4 from caller_enter_execution s 8#64 4 entry.live, (entered_caller_state s 8#64 4).2.1, entry.pc]
    rfl
  have pc : (finalMarked s).rip = base + 40#64 := by
    rw [mark.marker.cursor, savedPC, BitVec.add_assoc]
    rfl
  refine ⟨mark.text, entry.code, pc, ⟨?_, mark.marker.live, ?_, ?_⟩, ?_⟩
  · rw [mark.marker.index, markerOffset, ← BitVec.ofNat_add]
    rfl
  · rw [pc]
    exact (entry.code.code 40 (by decide +kernel)).1
  · rw [pc, BitVec.add_assoc]
    exact (entry.code.code 59 (by decide +kernel)).1
  · intro j _ fit
    rw [mark.marker.buffer, savedContext s entry.live, BitVec.add_assoc,
      ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
    exact entry.contextWrite _ (caller_region_contains_offset _ entry.contextValid _
      (by change 72 + j < 200; omega))

set_option maxRecDepth 8192 in
private theorem zero_path {base authority s firstIndex} (place : ZeroPlacement base authority s firstIndex)
    (n : Nat) (fit : firstIndex + n ≤ 128) : RepairedFinalPath base authority s (zeroPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have before := ih (by omega)
    have test := MachineSeedPath.fragment (place.test n (by omega))
    have clear := MachineSeedPath.fragment (place.clear n (by omega))
    exact before.trans (test.trans clear)

def padded (s : Cpu) (input : Input) :=
  zeroTested (zeroPrefix (finalMarked s) (paddingCount input.count))

structure Padded (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop where
  path : RepairedFinalPath base authority s (padded s input)
  text : loaded final base (padded s input)

set_option maxRecDepth 8192 in
theorem padding {base authority s input} (entry : Entry base authority s input) :
    Padded base authority s input := by
  let steps := paddingCount input.count
  have admitted := buffer_admitted entry
  have place := zeroPlacement_fromMemory admitted
  have fit : first input + steps = 128 := by
    unfold steps first paddingCount
    have remain := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
    omega
  have clear := zero_path place steps (Nat.le_of_eq fit)
  have finish := place.test steps (Nat.le_of_eq fit)
  have through := (opening entry).path.trans (clear.trans (MachineSeedPath.fragment finish))
  exact ⟨through, fragment_keepsOtherText finish entry.code
    (finalZero_keepsText admitted steps (Nat.le_of_eq fit))⟩

end Crypto.SHA512Final.X86_64
