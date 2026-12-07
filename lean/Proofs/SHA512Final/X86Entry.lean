import Proofs.SHA512Blocks.X86OrdinaryFinalMarker
import Reference.SHA512Final

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText
  fragment_keepsOtherText callerEnter_granted)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state
  enteredCaller callerStack)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64 (finalSaveCode finalSaved finalMarked finalMarkerCode seedDecode)
open Crypto.SHA512Blocks.X86_64.Caller (RepairedFinalAccess RepairedFinalPath FinalMarkerMemory
  finalMarker_fromMemory savedRead)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.SHA512OneShot.X86_64 (MarkerView mark_effect)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)

def context (s : Cpu) : Region := ⟨s.regs.get .rdi, 200⟩
def stack (s : Cpu) : Region := ⟨s.regs.get .rsp - 760#64, 760⟩
def saved (s : Cpu) : Region := ⟨s.regs.get .rsp - 48#64, 48⟩

structure Entry (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop where
  pc : s.rip = base
  live : s.ms = none
  text : loaded final base s
  code : CodeAuthority final base authority
  contextValid : (context s).Valid
  contextRead : ∀ p, (context s).Contains p → canonical p = true ∧ authority.readable p
  contextWrite : ∀ p, (context s).Contains p → canonical p = true ∧ authority.writable p
  stackValid : (stack s).Valid
  savedValid : (saved s).Valid
  stackWrite : ∀ p, (stack s).Contains p → canonical p = true ∧ authority.writable p
  savedContext : (context s).Disjoint (saved s)
  count : s.mem.readSize .q (s.regs.get .rdi + 64#64) = input.count

private theorem pushOffset (p : Val) (i j : Nat) (high : i < 6) :
    p - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j =
      p - 760#64 + BitVec.ofNat 64 (760 - 8 * (i + 1) + j) := by
  have sum : 8 * (i + 1) + (760 - 8 * (i + 1)) = 760 := by omega
  rw [BitVec.ofNat_add]
  have a := congrArg (BitVec.ofNat 64) sum
  rw [BitVec.ofNat_add] at a
  change _ = 760#64 at a
  rw [← a]
  bv_omega

theorem markerOffset (w : Val) :
    w &&& 127#64 = BitVec.ofNat 64 (w.toNat % 128) := by
  apply BitVec.eq_of_toNat_eq
  rw [Crypto.Reference.SHA512Digest.tailCount, BitVec.toNat_ofNat]
  apply (Nat.mod_eq_of_lt _).symm
  exact (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)

structure Opened (base : Val) (authority : Authority) (s : Cpu) (input : Input) : Prop where
  save : RepairedFinalAccess base authority s finalSaveCode
  mark : RepairedFinalAccess base authority (finalSaved s) finalMarkerCode
  savedPC : (finalSaved s).rip = base + 14#64
  savedLive : (finalSaved s).ms = none
  savedContext : (finalSaved s).regs.get .rdi = s.regs.get .rdi
  path : RepairedFinalPath base authority s (finalMarked s)
  text : loaded final base (finalMarked s)
  marker : MarkerView (finalSaved s) (finalMarked s) input.count
  count : (finalSaved s).mem.readSize .q (s.regs.get .rdi + 64#64) = input.count
  state : (finalMarked s).regs.get .rbx = s.regs.get .rdi
  output : (finalMarked s).regs.get .rbp = s.regs.get .rsi
  stack : (finalMarked s).regs.get .rsp = s.regs.get .rsp - 56#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem opening {base authority s input} (entry : Entry base authority s input) :
    Opened base authority s input := by
  let out := finalSaved s
  have reached : out = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 entry.live
  have shape := entered_caller_state s 8#64 4
  have alive : out.ms = none := by rw [reached, shape.1]; exact entry.live
  have pc : out.rip = base + 14#64 := by
    rw [reached, shape.2.1, entry.pc]
    rfl
  have ctxt : out.regs.get .rdi = s.regs.get .rdi := by
    rw [reached, shape.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have output : out.regs.get .rsi = s.regs.get .rsi := by
    rw [reached, shape.2.2.1, Regs.get_set_ne _ _ _ _ (by decide)]
  have afterSP : out.regs.get .rsp = s.regs.get .rsp - 56#64 := by
    rw [reached, shape.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]
    rfl
  have pushed (i : Nat) (fit : i < 6) (p : Val)
      (hit : DataByte ⟨true, s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)), 8⟩ p) :
      canonical p = true ∧ authority.writable p := by
    obtain ⟨j, small, address⟩ := hit
    change j < 8 at small
    subst p
    rw [pushOffset _ _ _ fit]
    exact entry.stackWrite _ (caller_region_contains_offset _ entry.stackValid _
      (by change 760 - 8 * (i + 1) + j < 760; omega))
  have save : RepairedFinalAccess base authority s finalSaveCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode final 0 finalSaveCode = true by decide +kernel)
      (by simpa only [show (BitVec.ofNat 64 0 : Val) = 0#64 from rfl, BitVec.add_zero] using entry.pc)
      entry.text entry.code (callerEnter_granted 8#64 4 entry.live pushed) alive
  have inCount (j : Nat) (fit : j < 8) :
      (context s).Contains (s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 64 = 64#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.contextValid _ (by change 64 + j < 200; omega)
  have count : out.mem.readSize .q (out.regs.get .rdi + 64#64) = input.count := by
    rw [ctxt]
    refine Eq.trans ?_ entry.count
    apply Mem.readN_congr _ _ _ 8
    intro j fit
    let p := s.regs.get .rdi + 64#64 + BitVec.ofNat 64 j
    have different : ¬(saved s).Contains p := fun h => entry.savedContext p ⟨inCount j fit, h⟩
    have distance := caller_outside_delta (saved s) entry.savedValid p different
    exact savedRead s entry.live p distance
  have rules : FinalMarkerMemory base authority out input.count := by
    refine ⟨fragment_keepsOtherText save entry.code entry.text, entry.code, pc, alive, count, ?_, ?_⟩
    · intro j small
      rw [ctxt]
      exact entry.contextRead _ (inCount j small)
    · rw [ctxt, markerOffset, BitVec.add_assoc,
        ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add]
      have remain := Nat.mod_lt input.count.toNat (by decide : 0 < 128)
      exact entry.contextWrite _ (caller_region_contains_offset _ entry.contextValid _
        (by change 72 + input.count.toNat % 128 < 200; omega))
  have mark := finalMarker_fromMemory rules
  have effect := mark_effect out input.count alive count
  exact ⟨save, mark, pc, alive, ctxt, (Crypto.SHA512Block.X86_64.MachineSeedPath.fragment save).trans
    (Crypto.SHA512Block.X86_64.MachineSeedPath.fragment mark),
    fragment_keepsOtherText mark entry.code rules.text, effect,
    (congrArg (fun p => out.mem.readSize .q (p + 64#64)) ctxt).symm.trans count, effect.context.trans ctxt,
    effect.output.trans output, effect.stack.trans afterSP⟩

end Crypto.SHA512Final.X86_64
