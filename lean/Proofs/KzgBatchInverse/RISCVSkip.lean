import Proofs.KzgBatchInverse.RISCVLookup

namespace Crypto.Kzg.BatchInverse.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)
open Crypto.RISCV64.Linked (checkFragment fragment_replay)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)

open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.ARM64.Imported (canWrite_write64)

theorem clear_grants (s : CPU)
    (w : ∀ j < 4, (Access.write (s.reg 22#5 + BitVec.ofNat 64 (8*j)) .double).permitted s.mem = true) :
    DataGrants skipZero s := by
  rw [step_bytes.2.2]
  simp (config := {decide := true}) [Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,DataGrants,Access.permitted,canWrite_write64]
  simpa (config := {decide := true}) [CPU.reg,Access.permitted] using And.intro (w 0 (by decide)) (And.intro (w 1 (by decide))
    (And.intro (w 2 (by decide)) (w 3 (by decide))))

theorem clear_public (s t : CPU) (pc : s.pc = t.pc) (dst : s.reg 22#5 = t.reg 22#5) :
    observations skipZero s = observations skipZero t ∧ (observations skipZero s).length ≤ 6 := by
  rw [step_bytes.2.2]
  simp (config := {decide := true}) [CPU.reg] at dst
  simp (config := {decide := true}) [Crypto.RISCV64.Width.store,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.reg,CPU.write,observations,pc,dst]

variable {c d : Context} {s t : CPU} {i : Nat}

theorem Cursor.skip_public (h : Cursor c i 230 s) (g : Cursor d i 230 t)
    (same : Public c d) (hi : i < c.req.count)
    (a : Addressed c i s) (z : Addressed d i t) :
    observations skipZero s = observations skipZero t ∧ (observations skipZero s).length ≤ 6 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have dst : s.reg 22#5 = t.reg 22#5 := by rw [a.output,z.output,same.req]
  exact clear_public s t pc dst

theorem Cursor.skip (h : Cursor c i 230 s) (hi : i < c.req.count) (a : Addressed c i s) :
    c.Path s (observations skipZero s) (execute skipZero s) ∧ Cursor c i 182 (execute skipZero s) ∧
      Stored (slot c.req.dest i) (view s) (view (execute skipZero s)) (encodeValue (0 : Fr)) := by
  have w := h.ready.writable (h.layout.output hi) (fun p hit => .inr (h.layout.valid.writes hi p hit))
  rw [← a.output] at w
  have eff := (step_effect s).2.2
  have path : c.Path s (observations skipZero s) (execute skipZero s) :=
    embed_main (fragment_replay (fragments c.entry).skipZeroOK h.pc h.ready.main h.ready.exec (clear_grants s w))
  have mem : view (execute skipZero s) = writeWords (view s) (slot c.req.dest i).base (fun _ => 0) 4 := by
    rw [eff,← a.output]
  have store : Stored (slot c.req.dest i) (view s) (view (execute skipZero s)) (encodeValue (0 : Fr)) := by
    rw [mem];exact stored_zero _ _ (h.layout.output hi).valid rfl
  refine ⟨path,⟨?_,h.active.output path (store.output h.layout.valid hi).2.2,?_⟩,store⟩
  · rw [eff];exact ⟨h.stack,h.dest,h.source,h.count,h.index⟩
  · rw [eff];change s.pc - 48#64 = _;rw [h.pc];bv_omega

end Crypto.Kzg.BatchInverse.RISCV64
