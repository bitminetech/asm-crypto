import Proofs.Ed25519Verify.RISCV64Segments

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64 (Op decodeChunk execute dataEvents scalar)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

private def move (dest src : Reg) : Op := scalar (.add dest 0 src) 2
def decoderSetup : List Op := [move 8 10, move 9 11, move 18 12, move 19 13, move 10 8, move 11 2]
def decoderBranch : Op := .core (.core (.jal 1#5 0xe4c#64))
def decoderDispatch : List Op := decoderSetup ++ [decoderBranch]
def decoderEntry (s : CPU) := execute decoderDispatch s

set_option maxRecDepth 16000 in
theorem decoder_dispatch_decodes : (parcels 14 7).mapM decodeChunk = some decoderDispatch := by
  decide +kernel

structure DecoderEntry (base : Addr) (s t : CPU) : Prop where
  pc : t.pc = base + 0xe90#64
  link : t.reg 1#5 = base + 72#64
  stack : t.reg 2#5 = s.reg 2#5
  key : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 2#5
  keepKey : t.reg 8#5 = s.reg 10#5
  keepMessage : t.reg 9#5 = s.reg 11#5
  keepSignature : t.reg 18#5 = s.reg 12#5
  keepFlag : t.reg 19#5 = s.reg 13#5
  memory : t.mem = s.mem

set_option maxHeartbeats 2500000 in
theorem decoder_entry (base : Addr) (s : CPU) (pc : s.pc = base + 56#64) :
    DecoderEntry base s (decoderEntry s) := by
  constructor <;>
    simp (config := {decide := true}) [decoderEntry, decoderDispatch, decoderSetup, decoderBranch,
      move, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step, CPU.reg, CPU.advance, CPU.put, pc, BitVec.add_assoc]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem decoder_dispatch_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 56#64) (even : s.pc.toNat % 2 = 0)
    (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode decoderDispatch s) (decoderEntry s) := by
  apply segment (start := 14) (count := 7) _ text
  · exact pc
  · exact even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro a member
    have empty : dataEvents decoderDispatch s = [] := rfl
    rw [empty] at member
    exact False.elim (List.not_mem_nil member)

end Crypto.Ed25519.Verify.RISCV64
