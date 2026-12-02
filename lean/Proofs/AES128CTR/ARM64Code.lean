import Models.AES128CTRImage
import Proofs.AES128CTR.Layout
import Proofs.Poly1305.ARM64Code

namespace Crypto.AES128CTR.ARM64

open Crypto.Keccak256.ARM64 (decodeChunk)

private def layout := checkedRoutine decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_layout :
    layout ctrOffset ctrInstructions [(0x54, expandOffset), (0x80, ctrXorOffset)] (ctrSize - 4) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem expand_layout :
    layout expandOffset expandInstructions
      [(0x68, bitsliceOffset), (0x70, sboxOffset), (0x7c, bitsliceOffset), (0xcc, bitsliceOffset)]
      (expandSize - 4) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_xor_layout :
    layout ctrXorOffset ctrXorInstructions [(0x84, encrypt4Offset)] (ctrXorSize - 4) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem encrypt4_layout :
    layout encrypt4Offset encrypt4Instructions
      [(0x2c, bitsliceOffset), (0x58, sboxOffset), (0x6c, mixOffset), (0x84, bitsliceOffset)]
      (encrypt4Size - 4) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem helper_layouts :
    layout bitsliceOffset bitsliceInstructions [] (bitsliceSize - 4) = true ∧
    layout sboxOffset sboxInstructions [] (sboxSize - 4) = true ∧
    layout mixOffset mixInstructions [] (mixSize - 4) = true := by
  decide +kernel

end Crypto.AES128CTR.ARM64
