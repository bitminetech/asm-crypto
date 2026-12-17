import Proofs.KzgProofImpl.RISCVStage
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
open Crypto.X25519.Invert.RISCV64 (dataGrants_append DataGrants)

theorem header_before1 (s : CPU) :
    let u := execute (header.take 1) s
    u.reg 12#5 = s.reg 12#5 ∧ u.mem = s.mem := by
  simp (config := {decide := true,maxSteps := 1000000}) [header,setupOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

theorem hitArgs_before9 (s : CPU) :
    let u := execute (hitArgs.take 9) s
    u.reg 13#5 = s.reg 20#5 + 655360#64 ∧ u.mem = s.mem := by
  rw [hitArgs_bytes]
  simp (config := {decide := true,maxSteps := 1000000}) [hitArgsOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

theorem linearArgs_before7 (s : CPU) :
    let u := execute (linearArgs.take 7) s
    u.reg 14#5 = s.reg 20#5 + 655360#64 ∧ u.mem = s.mem := by
  rw [linearArgs_bytes]
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgsOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

theorem linearArgs_before12 (s : CPU) :
    let u := execute (linearArgs.take 12) s
    u.reg 14#5 = s.reg 20#5 + 655360#64 ∧ u.mem = s.mem.write64 (s.reg 20#5 + 655360#64) 4096#64 := by
  rw [linearArgs_bytes]
  simp (config := {decide := true,maxSteps := 1000000}) [linearArgsOps,execute,Op.step,scalar,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.store,
    CPU.reg,CPU.put,CPU.write,CPU.advance,BitVec.add_assoc]
  all_goals rfl

private theorem header_ok : Crypto.RISCV64.Linked.checkFragment referenceImages () 54 header = true := by decide +kernel

theorem Running.header_path (h : Running c s) (init : Initialized c.entry s) (p : s.pc = c.base + 54#64) :
    c.Path s (observations header s) (execute header s) := by
  have a := h.active.ready
  have b := h.header_stage init p
  refine embed_main (fragment_replay (fragment c.entry 54 header (header_ok)) p a.main a.exec ?_)
  have ptr : s.reg 12#5 = c.req.length.base := init.third
  have ok1 (u : CPU) (e : u.reg 12#5 = c.req.length.base)
      (m : u.mem = s.mem) :
      DataGrants (header.drop 1) u := by
    refine ⟨?_,trivial⟩
    change ((Access.write (u.reg 12#5 + 0#64) .double).permitted u.mem && true) = true
    rw [e,m,BitVec.add_zero]
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,a.layout.aligned.length,beq_self_eq_true,
      Bool.true_and,Crypto.ARM64.Imported.canWrite_write64,h.grant_length]
  have z1 := header_before1 s
  rw [← List.take_append_drop 1 header,dataGrants_append]
  exact ⟨⟨rfl,trivial⟩,ok1 _ (z1.1.trans ptr) z1.2⟩

theorem Running.domainArgs_path (h : Running c s) (p : s.pc = c.base + 64#64) :
    c.Path s (observations domainArgs s) (execute domainArgs s) := by
  have a := h.active.ready
  have b := h.domainArgs_stage p
  refine embed_main (fragment_replay (fragment c.entry 64 domainArgs (fragments.domainArgsOK)) p a.main a.exec ?_)
  rw [domainArgs_bytes];exact ⟨rfl,trivial⟩

theorem Running.hitArgs_path (h : Running c s) (p : s.pc = c.base + 194#64) :
    c.Path s (observations hitArgs s) (execute hitArgs s) := by
  have a := h.active.ready
  have b := h.hitArgs_stage p
  refine embed_main (fragment_replay (fragment c.entry 194 hitArgs (fragments.hitArgsOK)) p a.main a.exec ?_)
  have ptr : s.reg 20#5 + 655360#64 = c.req.length.base := by rw [h.regs.work];rfl
  have ok9 (u : CPU) (e : u.reg 13#5 = c.req.length.base)
      (m : u.mem = s.mem) :
      DataGrants (hitArgs.drop 9) u := by
    refine ⟨?_,trivial⟩
    change ((Access.write (u.reg 13#5 + 0#64) .double).permitted u.mem && true) = true
    rw [e,m,BitVec.add_zero]
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,a.layout.aligned.length,beq_self_eq_true,
      Bool.true_and,Crypto.ARM64.Imported.canWrite_write64,h.grant_length]
  have z9 := hitArgs_before9 s
  rw [← List.take_append_drop 9 hitArgs,dataGrants_append]
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,ok9 _ (z9.1.trans ptr) z9.2⟩

theorem Running.linearArgs_path (h : Running c s) (p : s.pc = c.base + 274#64) :
    c.Path s (observations linearArgs s) (execute linearArgs s) := by
  have a := h.active.ready
  have b := h.linearArgs_stage p
  refine embed_main (fragment_replay (fragment c.entry 274 linearArgs (fragments.linearArgsOK)) p a.main a.exec ?_)
  have ptr : s.reg 20#5 + 655360#64 = c.req.length.base := by rw [h.regs.work];rfl
  have ok7 (u : CPU) (e : u.reg 14#5 = c.req.length.base)
      (m : u.mem = s.mem) :
      DataGrants (linearArgs.drop 7 |>.take 5) u := by
    refine ⟨?_,rfl,rfl,rfl,rfl,trivial⟩
    change ((Access.write (u.reg 14#5 + 0#64) .double).permitted u.mem && true) = true
    rw [e,m,BitVec.add_zero]
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,a.layout.aligned.length,beq_self_eq_true,
      Bool.true_and,Crypto.ARM64.Imported.canWrite_write64,h.grant_length]
  have z7 := linearArgs_before7 s
  have ok12 (u : CPU) (e : u.reg 14#5 = c.req.length.base)
      (m : u.mem = s.mem.write64 c.req.length.base 4096#64) :
      DataGrants (linearArgs.drop 12) u := by
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
    change ((Access.write (u.reg 14#5 + 8#64) .double).permitted u.mem && true) = true
    rw [e,m,show c.req.length.base + 8#64 = c.req.arena.base by simp only [Request.length,Request.arena,Crypto.HMACSHA256.regionSlice,BitVec.add_assoc];rfl]
    simp only [Access.permitted,Crypto.RISCV64.Width.bytes,a.layout.aligned.arena,beq_self_eq_true,
      Bool.true_and,Crypto.ARM64.Imported.canWrite_write64,h.grant_arena]
  have z12 := linearArgs_before12 s
  have split : linearArgs = (linearArgs.take 7 ++ ((linearArgs.drop 7).take 5)) ++ linearArgs.drop 12 := by decide +kernel
  rw [split,dataGrants_append,dataGrants_append]
  refine ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,ok7 _ (z7.1.trans ptr) z7.2⟩,?_⟩
  have mem : (execute (linearArgs.take 12) s).mem = s.mem.write64 c.req.length.base 4096#64 := by rw [z12.2,ptr]
  exact ok12 (execute (linearArgs.take 12) s) (z12.1.trans ptr) mem

end Crypto.Kzg.ProofImpl.RISCV64
