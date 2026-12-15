import Proofs.Secp256k1ECDH.X86SerializeWord

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator encode)

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 23000
set_option maxHeartbeats 3000000

def coordinateMemory (s : Cpu) (off : Nat) : Mem :=
  let m1 := s.mem.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 off) (Value.bswap .q (s.regs.get .r11))
  let m2 := m1.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 (off + 8)) (Value.bswap .q (s.regs.get .r10))
  let m3 := m2.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 (off + 16)) (Value.bswap .q (s.regs.get .r9))
  m3.writeSize .q (s.regs.get .rbp + BitVec.ofNat 64 (off + 24)) (Value.bswap .q (s.regs.get .r8))

structure CoordinateEmitted (off : Nat) (s t : Cpu) : Prop where
  memory : t.mem = coordinateMemory s off
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  pc : t.rip = s.rip + 40#64
  live : t.ms = s.ms

theorem coordinate_emitted (s : Cpu) (off : Nat) (live : s.ms = none) :
    CoordinateEmitted off s (execute (coordinateOutput off) s) := by
  simp only [coordinateOutput, execute_append, coordinate_word_effect, live]
  constructor <;> simp (config := {decide := true}) [coordinateMemory, Regs.get_set_ne,
    Regs.get_set_same, BitVec.add_assoc, live]

end Crypto.Secp256k1.ECDH.X86_64
