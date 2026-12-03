import Proofs.RISCV64.Generated.SailHKDFSHA256ExtractDecode.Part0

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedHKDFSHA256ExtractStarts : List Nat := hkdfsha256extractDecodeStarts0

theorem hkdfsha256extractDecodeStartsComplete : (instructionStarts (fun idx => Crypto.HKDFSHA256.RISCV64.extract.image[idx]!.toBitVec) Crypto.HKDFSHA256.RISCV64.extract.image.size 0 (Crypto.HKDFSHA256.RISCV64.extract.image.size / 2)) = some checkedHKDFSHA256ExtractStarts := by
  decide +kernel

theorem hkdfsha256extractDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedHKDFSHA256ExtractStarts) : (HMACImageDecodeAt Crypto.HKDFSHA256.RISCV64.extract) s off := by
  exact hkdfsha256extractDecodePart0 s profile off h

#print axioms hkdfsha256extractDecodeStartsComplete
#print axioms hkdfsha256extractDecodeAtStarts

end Crypto.RISCV64.SailPort
