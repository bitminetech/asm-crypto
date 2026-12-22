import Proofs.P256Verify.X86Restore

namespace Crypto.P256.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)

def publish : List Instr :=
  [⟨.mov .q (.mem (fromReg .rbx 0)) (.reg .rbp), 3⟩, ⟨.mov .d (.reg .rax) (.imm 0), 5⟩]

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem publish_bytes : span 211 2 = publish := by decide +kernel
theorem save_bytes : span 0 7 = saveCode := by decide +kernel

theorem opening_checked : checkFragment 0 saveCode = true := by
  decide +kernel

theorem publish_checked : checkFragment 1100 publish = true := by
  decide +kernel

theorem closing_checked : checkFragment 1108 restoreCode = true := by
  decide +kernel

end Crypto.P256.Verify.X86_64
