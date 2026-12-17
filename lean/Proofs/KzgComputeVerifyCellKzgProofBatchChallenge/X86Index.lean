import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Loop
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86CallSetup

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.ChaCha20.X86_64 (execute fromReg)

theorem index_effect (s : Cpu) (b : Buffers) (q : Request) (i : Fin q.n)
    (v : b.Valid q) (p : b.Payload q (byteView s.mem))
    (live : s.ms = none) (target : canonical (s.rip + 302#64) = true)
    (ptr : s.regs.get .rbp = b.commitmentIndices.data)
    (cursor : s.regs.get .rax = BitVec.ofNat 64 i.val)
    (count : s.mem.readSize .q (s.regs.get .rsp) = BitVec.ofNat 64 q.m) :
    let u := execute (readIndex ++ indexBad) s
    u.rip = s.rip + (if q.commitmentIndices[i.val].toNat < q.m then 15#64 else 302#64) ∧
    u.mem = s.mem ∧ u.ms = none ∧ u.flags.df = s.flags.df ∧
    ∀ r : GPR, r ≠ .rcx → u.regs.get r = s.regs.get r := by
  have address : b.commitmentIndices.data + BitVec.ofNat 64 i.val * 8#64 =
      (b.commitmentIndices.item 8 i.val).base := by
    have eq := b.commitmentIndices.scaled i.val 8
    exact (BitVec.add_comm _ _).trans eq
  let value := (byteView s.mem).read64 (b.commitmentIndices.item 8 i.val).base
  let t : Cpu := {s with regs := s.regs.set .rcx value, rip := s.rip + 5#64}
  have load : execute (readIndex.take 1) s = t := by
    simp only [readIndex_bytes,readIndexOps,List.take_succ_cons,List.take_zero,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ live rfl]
    simp [t,value,Value.writeView_q,Ea.addr,Ea.offset,Scale.toVal,ptr,cursor,address,byteView_read64]
  have eq : execute (readIndex ++ indexBad) s = execute ((readIndex.drop 1) ++ indexBad) t := by
    rw [← load,← Crypto.Poly1305.X86_64.execute_append,← List.append_assoc,List.take_append_drop]
  rw [eq,indexBad_effect t live (by simp only [t,BitVec.add_assoc];exact target)]
  have range := p.in_range v i
  unfold Request.indexOK at range
  simp only [BitVec.toNat_ofNat] at range
  simp (config := {decide := true}) [boundState,t,value,count,live,Regs.get_set_same,
    Regs.get_set_ne,Flags.sub,Flags.fromResult,BitVec.add_assoc]
  constructor
  · split <;> rename_i h
    · rw [if_pos (range.mp h)];rfl
    · rw [if_neg (mt range.mpr h)];rfl
  · intro r ne;exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)

#print axioms index_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
