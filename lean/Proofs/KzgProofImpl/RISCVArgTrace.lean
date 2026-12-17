import Proofs.KzgProofImpl.RISCVArgPath
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

theorem header_public (h : Running c s) (g : Running d t) (same : Public c d)
    (a : Initialized c.entry s) (b : Initialized d.entry t)
    (p : s.pc = c.base + 54#64) (q : t.pc = d.base + 54#64) :
    observations header s = observations header t ∧ (observations header s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.reg 20#5 = t.reg 20#5 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  have addr : s.reg 12#5 = t.reg 12#5 := by
    rw [show s.reg 12#5 = c.req.length.base from a.third,show t.reg 12#5 = d.req.length.base from b.third,same.req]
  simp (config := {decide := true}) [CPU.reg] at addr
  simp (config := {decide := true,maxSteps := 1000000}) [header,setupOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,Crypto.RISCV64.Width.store,pc,addr]
  all_goals repeat first | rfl | constructor

theorem domainArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 64#64) (q : t.pc = d.base + 64#64) :
    observations domainArgs s = observations domainArgs t ∧ (observations domainArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.reg 20#5 = t.reg 20#5 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true,maxSteps := 1000000}) [domainArgs_bytes,domainArgsOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,Crypto.RISCV64.Width.store,pc,work]
  all_goals repeat first | rfl | constructor

theorem hitArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 194#64) (q : t.pc = d.base + 194#64) :
    observations hitArgs s = observations hitArgs t ∧ (observations hitArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.reg 20#5 = t.reg 20#5 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) [CPU.reg] at work
  simp (config := {decide := true,maxSteps := 1000000}) [hitArgs_bytes,hitArgsOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,Crypto.RISCV64.Width.store,pc,work]
  all_goals repeat first | rfl | constructor

theorem linearArgs_public (h : Running c s) (g : Running d t) (same : Public c d)
    (p : s.pc = c.base + 274#64) (q : t.pc = d.base + 274#64) :
    observations linearArgs s = observations linearArgs t ∧ (observations linearArgs s).length ≤ 20 := by
  have pc : s.pc = t.pc := by rw [p,q,same.base]
  have sp : s.reg 2#5 = t.reg 2#5 := h.regs.stack.trans ((congrArg Stack.low same.stack).trans g.regs.stack.symm)
  have work : s.reg 20#5 = t.reg 20#5 := h.regs.work.trans ((congrArg Request.work same.req).trans g.regs.work.symm)
  simp (config := {decide := true}) [CPU.reg] at work
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgs_bytes,linearArgsOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,Crypto.RISCV64.Width.store,pc,work]
  all_goals repeat first | rfl | constructor

end Crypto.Kzg.ProofImpl.RISCV64
