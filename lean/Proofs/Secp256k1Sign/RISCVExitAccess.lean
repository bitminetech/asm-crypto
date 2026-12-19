import Proofs.Secp256k1Sign.RISCVExitCode

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8)

set_option maxRecDepth 29000
set_option maxHeartbeats 4500000

def Readable (m : Memory) (p : Addr) :=
  ∀ i : Fin 4, (Access.read (p + BitVec.ofNat 64 (8 * i.val)) .double).permitted m = true

structure ExitAccess (s : CPU) : Prop where
  rx : Readable s.mem (s.reg 2 + 128#64)
  ry : Readable s.mem (s.reg 2 + 160#64)
  pool : Readable s.mem (s.reg 25)
  half : Readable s.mem (s.pc + 0x1c6c#64)
  src : ∀ i : Fin 32, (Access.read (s.reg 2 + 128#64 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true
  dst : ∀ i : Fin 64, (Access.write (s.reg 19 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true

theorem exhaustion_data (s : CPU) : DataGrants exhaustion s := ⟨rfl,rfl,trivial⟩

theorem fetch_grants {s : CPU} (off : Addr) (h : Readable s.mem (s.reg 2 + off)) :
    DataGrants (fetchWords off 2) s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg,BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [fetchWords,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d]

theorem recovery_grants {s : CPU} (x : Readable s.mem (s.reg 2 + 128#64)) (p : Readable s.mem (s.reg 25)) :
    DataGrants recovery s := by
  have f := fetch_effect s 128 2
  let t := runOps (fetchWords 128 2) s
  have pool : Readable t.mem (t.reg 25) := by unfold t; rw [f.memory,f.table]; exact p
  have gateOK := gate_grants t (by simpa using pool 0) (pool 1) (pool 2) (pool 3)
  rw [gate,dataGrants_append,check,dataGrants_append] at gateOK
  rw [recovery,dataGrants_append,dataGrants_append]
  exact ⟨⟨fetch_grants _ x,gateOK.1.1⟩,rfl,rfl,trivial⟩

theorem low_grants (s : CPU) (h : Readable s.mem (s.pc + 0x1bba#64))
    (pool : Readable s.mem (s.reg 25)) (stored : Readable s.mem (s.reg 2 + 160#64)) :
    DataGrants normalize s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := pool 0
  have f := pool 1
  have g := pool 2
  have i := pool 3
  have j := stored 0
  have k := stored 1
  have l := stored 2
  have n := stored 3
  simp [CPU.reg,BitVec.add_assoc] at a b c d e f g i j k l n
  simp (config := {decide := true}) [normalize,aboveHalf,aboveNext,negateScalar,negateNext,chooseLow,lowLane,lowLt,lowSub,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d,e,f,g,i,j,k,l,n]

end Crypto.Secp256k1.Sign.RISCV64
