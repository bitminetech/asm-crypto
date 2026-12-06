import Proofs.Ed25519PublicKey.X86CallerSHAFinalDispatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority caller_enter_execution entered_caller_state)
open Crypto.Ed25519.PublicKey (CallerGeometry)

structure SHAFinalSaveMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  pc : s.rip = base
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  stack : ∀ j < 48, canonical ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j)

set_option maxRecDepth 8192 in
theorem seedFinal_saveFromMemory {base auth s} (entry : SHAFinalSaveMemory base auth s) :
    FinalAccess base auth s finalSaveCode := by
  have saved := caller_enter_execution s 8#64 4 entry.live
  have live : (run finalSaveCode s).ms = none := by
    rw [show run finalSaveCode s = _ from saved, (entered_caller_state s 8#64 4).1]
    exact entry.live
  exact fragmentPlacement_fromText (off := 0) (by decide +kernel) (by simpa using entry.pc) entry.text entry.code
    (shaFrameSave_grants entry.live entry.stack) live

set_option maxRecDepth 8192 in
theorem publicKeySHA_finalSaveMemory {windows base auth s seed} (caller : CallerSHAFinalMemory windows base auth s)
    (seedData : CallerHashSeed windows s seed)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    SHAFinalSaveMemory (imageBase windows base .sha512 + 400#64) auth
      (wrapperFinalEntry (expandSHAEntry windows (publicExpandEntry s))) := by
  have entry := publicKeySHA_finalDispatch caller seedData geometry
  refine ⟨entry.place.live, entry.place.pc, entry.text, entry.code, ?_⟩
  intro j fit
  rw [entry.stack, BitVec.sub_sub, show 656#64 + 48#64 = 704#64 from rfl]
  exact caller.copy.update.save j fit

end Crypto.Ed25519.PublicKey.X86_64
