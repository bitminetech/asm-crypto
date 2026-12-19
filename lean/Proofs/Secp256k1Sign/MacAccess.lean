import Proofs.Secp256k1Sign.MacLayout
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.Secp256k1.Sign
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)
open Arm64 (Memory)

set_option maxHeartbeats 1700000

variable {sp : BitVec 64} {off : Nat} {m : Memory}

theorem mac_word_cell (hi : sp.toNat + 424 ≤ 2^64) (bound : off ≤ 392)
    (i : Fin 4) (b : Nat) (lt : b < 8) :
    MacCell sp (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8*i.val) + BitVec.ofNat 64 b) := by
  unfold MacCell
  have := i.isLt
  bv_omega

theorem mac_word_align
    (align : sp.toNat % 16 = 0) (multiple : off % 8 = 0) (i : Fin 4) :
    (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 (8*i.val)).toNat % 8 = 0 := by
  have := i.isLt
  bv_omega

theorem mac_word_read (hi : sp.toNat + 424 ≤ 2^64)
    (granted : ∀ q, MacCell sp q → m.canRead q 1 = true) (i : Fin 4) :
    m.canRead (sp + 392#64 + BitVec.ofNat 64 (8*i.val)) 8 = true :=
  caller_read_of_bytes _ _ _ (fun b hb => granted _ (mac_word_cell hi (off := 392) (by decide) i b hb))

theorem mac_word_write (hi : sp.toNat + 424 ≤ 2^64)
    (granted : ∀ q, MacCell sp q → m.canWrite q 1 = true) (key : Bool) (i : Fin 4) :
    m.canWrite (sp + (if key then 24#64 else 88#64) + BitVec.ofNat 64 (8*i.val)) 8 = true := by
  apply caller_write_of_bytes
  intro b hb
  apply granted
  cases key
  · exact mac_word_cell hi (off := 88) (by decide) i b hb
  · exact mac_word_cell hi (off := 24) (by decide) i b hb

end Crypto.Secp256k1.Sign
