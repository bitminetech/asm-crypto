import Proofs.KzgFft.RISCVLoopCopy

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : CPU}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.BlsG1Neg.RISCV64 (copyIterations copyEventsSeries copyEvents)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.Poly1305.RISCV64 (execute)

def moveEvents (scale : Bool) (s : CPU) :=
  observations (lead scale) s ++ copyEventsSeries (s.pc + (if scale then 12#64 else 14#64))
    (source s scale) (dest s scale) 4

theorem move_trace (scale : Bool) (pc : s.pc = t.pc) (src : source s scale = source t scale)
    (dst : dest s scale = dest t scale) :
    moveEvents scale s = moveEvents scale t ∧ (moveEvents scale s).length ≤ 30 := by
  have eq : observations (lead scale) s = observations (lead scale) t ∧ (observations (lead scale) s).length = 5 := by
    cases scale <;> simp (config := {decide := true}) [lead,copyOps,scaleCopyOps,pc,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,CPU.write,
    Crypto.RISCV64.Width.store,CPU.reg]
  unfold moveEvents
  rw [pc,src,dst,List.length_append,eq.2,eq.1]
  exact ⟨rfl,by simp [copyEventsSeries,copyEvents]⟩

theorem transfer_path (scale : Bool) (r : Ready c s) (site : s.pc = c.base + BitVec.ofNat 64 (startAt scale))
    {a b : Region} (input : Block c.req c.frame a) (output : Output c.req c.frame b)
    (fromSrc : source s scale = a.base) (toDst : dest s scale = b.base) :
    c.Path s (moveEvents scale s) (runCode (transfer scale) s) := by
  let u := runCode (lead scale) s
  have grants : DataGrants (lead scale) s := by
    cases scale <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have front : c.Path s (observations (lead scale) s) u :=
    Linked.fragment_replay (main_checked c.base (loop_check scale).1) site r.code r.exec grants
  obtain ⟨src,dst,count,pc,mem,_⟩ := lead_effect s scale
  have x : u.reg 29#5 = a.base := src.trans fromSrc
  have y : u.reg 30#5 = b.base := dst.trans toDst
  have body : u.pc = c.base + BitVec.ofNat 64 (bodyAt scale) := by
    rw [show u.pc = _ from pc,site,BitVec.add_assoc]
    cases scale <;> rfl
  have auth := Crypto.Kzg.ShiftVals.RISCV64.seed_grants u
    (by rw [x];exact input.aligned) (by rw [y];exact output.aligned)
    (by
      rw [x,show u.mem = _ from mem]
      simpa using caller_region_read _ a input.valid (fun p hp => r.read p (input.readable p hp))
        0 32 (by rw [input.width]))
    (by
      rw [y,show u.mem = _ from mem]
      simpa using caller_region_write _ b output.valid (fun p hp => r.write p (output.writable p hp).symm)
        0 32 (by rw [output.width]))
  have tail := loop_path (c := c) scale 4 (by decide) (fun _ => body) count
    (front.keeps_code r.code) ⟨r.exec.align,(exec_of_perm front.keeps_permissions _ _).trans r.exec.executable⟩ auth
  have final : runCode (transfer scale) s = execute (copyIterations 4) u := by
    unfold transfer runCode
    rw [List.foldl_append]
    exact embed_run _ u
  rw [final,moveEvents,← pc,← src,← dst]
  exact front.append tail

#print axioms transfer_path
end Crypto.Kzg.Fft.RISCV64
