import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part0
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part1
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part2
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part3
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part4
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part5
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part6
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part7
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part8
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part9
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part10
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part11
import Proofs.RISCV64.Generated.SailEd25519PointDecodeDecode.Part12

namespace Crypto.RISCV64.SailPort

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

def checkedEd25519PointDecodeStarts : List Nat := ed25519pointdecodeDecodeStarts0 ++ (ed25519pointdecodeDecodeStarts1 ++ (ed25519pointdecodeDecodeStarts2 ++ (ed25519pointdecodeDecodeStarts3 ++ (ed25519pointdecodeDecodeStarts4 ++ (ed25519pointdecodeDecodeStarts5 ++ (ed25519pointdecodeDecodeStarts6 ++ (ed25519pointdecodeDecodeStarts7 ++ (ed25519pointdecodeDecodeStarts8 ++ (ed25519pointdecodeDecodeStarts9 ++ (ed25519pointdecodeDecodeStarts10 ++ (ed25519pointdecodeDecodeStarts11 ++ (ed25519pointdecodeDecodeStarts12))))))))))))

theorem ed25519pointdecodeDecodeStartsComplete : some (List.range Crypto.Ed25519.PointDecode.RISCV64.instructions.length) = some checkedEd25519PointDecodeStarts := by
  decide +kernel

theorem ed25519pointdecodeDecodeAtStarts (s : RegisterMachine) (profile : DecodeProfile s)
    (off : Nat) (h : off ∈ checkedEd25519PointDecodeStarts) : (ChunkImageDecodeAt Crypto.Ed25519.PublicKey.RISCV64.nativeInstruction Crypto.Ed25519.PublicKey.RISCV64.decodeNative Crypto.Ed25519.PointDecode.RISCV64.instructions) s off := by
  simp only [checkedEd25519PointDecodeStarts, List.mem_append] at h
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12
  · exact ed25519pointdecodeDecodePart0 s profile off h0
  · exact ed25519pointdecodeDecodePart1 s profile off h1
  · exact ed25519pointdecodeDecodePart2 s profile off h2
  · exact ed25519pointdecodeDecodePart3 s profile off h3
  · exact ed25519pointdecodeDecodePart4 s profile off h4
  · exact ed25519pointdecodeDecodePart5 s profile off h5
  · exact ed25519pointdecodeDecodePart6 s profile off h6
  · exact ed25519pointdecodeDecodePart7 s profile off h7
  · exact ed25519pointdecodeDecodePart8 s profile off h8
  · exact ed25519pointdecodeDecodePart9 s profile off h9
  · exact ed25519pointdecodeDecodePart10 s profile off h10
  · exact ed25519pointdecodeDecodePart11 s profile off h11
  · exact ed25519pointdecodeDecodePart12 s profile off h12

#print axioms ed25519pointdecodeDecodeStartsComplete
#print axioms ed25519pointdecodeDecodeAtStarts

end Crypto.RISCV64.SailPort
