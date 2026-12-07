import Proofs.SHA512Blocks.X86OrdinaryUpdateEntry
import Proofs.SHA512Blocks.X86SeedUpdate

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.SHA512Block.X86_64 (seedDecode updateSaveCode updateSaved)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (enteredCaller caller_enter_execution entered_caller_state callerStack)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsOtherText observedDataGrants callerEnter_granted)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

theorem callerFrameAddress (s : Cpu) (n : Nat) (fits : n ≤ 1032) :
    s.regs.get .rsp - BitVec.ofNat 64 n = s.regs.get .rsp - 1032#64 + BitVec.ofNat 64 (1032 - n) := by
  have h : (1032#64 : Val) = BitVec.ofNat 64 n + BitVec.ofNat 64 (1032 - n) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le fits]
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

structure OrdinaryUpdateSaved (base : Val) (rights : Authority) (s : Cpu) : Prop where
  admission : RepairedUpdateAccess (base + 176#64) rights (updateEntry s) updateSaveCode
  code : loaded update (base + 176#64) (updateSaved (updateEntry s))
  pc : (updateSaved (updateEntry s)).rip = base + 190#64
  stack : (updateSaved (updateEntry s)).regs.get .rsp = s.regs.get .rsp - 328#64
  live : (updateSaved (updateEntry s)).ms = none
  context : (updateSaved (updateEntry s)).regs.get .rdi = s.regs.get .rsp - 264#64
  descriptor : (updateSaved (updateEntry s)).regs.get .rsi = s.regs.get .rdi

set_option maxRecDepth 8192 in
theorem ordinaryUpdateSave {base : Val} {s : Cpu} {message : ByteList} {extent : Nat} {auth : Authority}
    (caller : CallerEntry base s message extent auth) :
    OrdinaryUpdateSaved base (logicalAuthority base s message extent) s := by
  let rights := logicalAuthority base s message extent
  let entry := updateEntry s
  let out := updateSaved entry
  have site := ordinaryUpdateEntry caller
  have loadedCode := codeAuthority caller update 176 (by decide +kernel)
  have stable : out = enteredCaller entry 8#64 4 := caller_enter_execution entry 8#64 4 site.target.live
  have frame := entered_caller_state entry 8#64 4
  have positioned : out.rip = base + 190#64 := by
    rw [stable, frame.2.1, show entry.rip = _ from site.pc, BitVec.add_assoc]; rfl
  have stack : out.regs.get .rsp = s.regs.get .rsp - 328#64 := by
    rw [stable, frame.2.2.1, Regs.get_set_same, callerStack, show entry.regs.get .rsp = _ from site.stack,
      BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have live : out.ms = none := by rw [stable, frame.1]; exact site.target.live
  have untouched (r : GPR) (different : r ≠ .rsp) : out.regs.get r = entry.regs.get r := by
    rw [stable, frame.2.2.1]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm different)
  have grants : observedDataGrants rights updateSaveCode entry :=
    callerEnter_granted 8#64 4 site.target.live (fun i hi p ⟨j, hj, eq⟩ => by
      change j < 8 at hj
      subst p
      have position : entry.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) =
          (callMemory base s extent).frame.base + BitVec.ofNat 64 (1032 - (272 + 8 * (i + 1))) := by
        rw [show entry.regs.get .rsp = s.regs.get .rsp - 272#64 from site.stack, BitVec.sub_sub,
          ← show BitVec.ofNat 64 272 = 272#64 from rfl, ← BitVec.ofNat_add]
        exact callerFrameAddress s _ (by omega)
      rw [position, BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset (callMemory base s extent).frame caller.memory.frameValid
        (1032 - (272 + 8 * (i + 1)) + j) (by change 1032 - (272 + 8 * (i + 1)) + j < 1032; omega)
      exact ⟨caller.canonical _ (.inr (.inr inside)), .inr inside⟩)
  have placed : RepairedUpdateAccess (base + 176#64) rights entry updateSaveCode :=
    fragmentPlacement_fromText (show checkedFragment seedDecode update 0 updateSaveCode = true by decide +kernel)
      (by simpa using site.pc) site.text loadedCode grants live
  exact ⟨placed, fragment_keepsOtherText placed loadedCode site.text, positioned, stack, live,
    (untouched .rdi (by decide)).trans site.context, (untouched .rsi (by decide)).trans site.descriptor⟩

end Crypto.SHA512Blocks.X86_64.Caller
