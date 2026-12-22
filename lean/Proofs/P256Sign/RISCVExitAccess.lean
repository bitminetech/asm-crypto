import Proofs.P256Sign.RISCVExitCode

namespace Crypto.P256.Sign.RISCV64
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

private def regLess (dst lhs rhs : Reg) : Op := .core (.core (.sltu dst lhs rhs))
private def regMinus (dst lhs rhs : Reg) : Op := .core (.core (.core (.core (.sub dst lhs rhs))))

theorem reduction_grants {s : CPU} (h : Readable s.mem (s.reg 25)) :
    DataGrants reduction s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [CPU.reg] at a b c d
  have tail (dst r : Reg) (off : Addr) : subtractNext dst r off =
      [scalar (.load .double 30 25 off) 4,regLess 31 r 30,regMinus dst r 30,
       regLess 30 dst 29,regMinus dst dst 29,scalar (.or 29 31 30) 4] := rfl
  have front : subtractOrder =
      [scalar (.load .double 30 25 0) 4,regLess 29 14 30,regMinus 5 14 30] ++
      subtractNext 6 15 8 ++ subtractNext 7 16 16 ++ subtractNext 28 17 24 := rfl
  simp (config := {decide := true}) [reduction, front, tail, chooseReduced, selectLane,
    DataGrants, regLess, regMinus, scalar, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, a,b,c,d]

theorem recovery_grants {s : CPU} (x : Readable s.mem (s.reg 2 + 128#64)) (p : Readable s.mem (s.reg 25)) :
    DataGrants recovery s := by
  have f := fetch_effect s 128 2
  rw [recovery,dataGrants_append]
  refine ⟨fetch_grants _ x,reduction_grants ?_⟩
  rw [f.memory,f.table]
  exact p

end Crypto.P256.Sign.RISCV64
