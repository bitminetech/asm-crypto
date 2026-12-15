import Proofs.KzgBatchInverse.X86Gate
import Proofs.KzgBatchInverse.X86CallTrace

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)


structure Passed (c : Context) (i off : Nat) (s t : Cpu) (es : List (Event)) : Prop where
  path : c.Path s es t
  regs : Cursor c i off t
  mem : view t = view s

variable {c d : Context} {s t : Cpu} {i : Nat}

theorem Cursor.front_public (h : Cursor c i 67 s) (g : Cursor d i 67 t) (same : Public c d) :
    parentTrace gate s = parentTrace gate t ∧ (parentTrace gate s).length ≤ 2 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.1]
  simp only [parentTrace,cmp_effect _ _ _ h.live,cmp_effect _ _ _ g.live,pc]
  exact ⟨rfl,Nat.le_refl _⟩

theorem Cursor.front_step (h : Cursor c i 67 s) :
    Passed c i (if s.regs.get .r13 < s.regs.get .r12 then 76 else 206) s (execute gate s) (parentTrace gate s) := by
  have tgt : canonical (s.rip + 139#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.ready.canonical_at 206 (by decide)
  obtain ⟨next,regs,mem,live⟩ := end_effect s h.live tgt
  have path : c.Path s (parentTrace gate s) (execute gate s) :=
    .main (fragment_replay (fragments c.adx).gateOK h.pc h.ready.code h.ready.rights
      (by rw [gate_bytes.1];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live)
  have eq := congrArg byteView mem
  refine ⟨path,⟨⟨live,?_,?_,?_,?_,?_⟩,h.active.same path eq,?_⟩,eq⟩
  · rw [regs,h.stack]
  · rw [regs,h.dest]
  · rw [regs,h.source]
  · rw [regs,h.count]
  · rw [regs,h.index]
  · rw [next,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.front_more (h : Cursor c i 67 s) (hi : i < c.req.count) :
    Passed c i 76 s (execute gate s) (parentTrace gate s) := by
  simpa only [if_pos (h.before hi)] using h.front_step

theorem Cursor.front_end (h : Cursor c i 67 s) (hi : i = c.req.count) :
    Passed c i 206 s (execute gate s) (parentTrace gate s) := by
  simpa only [if_neg (h.boundary hi)] using h.front_step

theorem Cursor.back_public (h : Cursor c i 220 s) (g : Cursor d i 220 t) (same : Public c d) :
    parentTrace backGate s = parentTrace backGate t ∧ (parentTrace backGate s).length ≤ 2 := by
  have pc : s.rip = t.rip := by rw [h.pc,g.pc,same.base]
  rw [gate_bytes.2]
  simp only [parentTrace,count_test _ h.live,count_test _ g.live,countTested,pc]
  exact ⟨rfl,Nat.le_refl _⟩

theorem Cursor.back_step (h : Cursor c i 220 s) :
    Passed c i (if s.regs.get .r13 = 0#64 then 395 else 229) s (execute backGate s) (parentTrace backGate s) := by
  have tgt : canonical (s.rip + 175#64) = true := by
    rw [h.pc,BitVec.add_assoc]
    exact h.ready.canonical_at 395 (by decide)
  obtain ⟨next,regs,mem,live⟩ := empty_branch s h.live tgt
  have path : c.Path s (parentTrace backGate s) (execute backGate s) :=
    .main (fragment_replay (fragments c.adx).backGateOK h.pc h.ready.code h.ready.rights
      (by rw [gate_bytes.2];exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩) live)
  have eq := congrArg byteView mem
  refine ⟨path,⟨⟨live,?_,?_,?_,?_,?_⟩,h.active.same path eq,?_⟩,eq⟩
  · rw [regs,h.stack]
  · rw [regs,h.dest]
  · rw [regs,h.source]
  · rw [regs,h.count]
  · rw [regs,h.index]
  · rw [next,h.pc,BitVec.add_assoc]
    split <;> rfl

theorem Cursor.back_more (h : Cursor c (i+1) 220 s) (hi : i < c.req.count) :
    Passed c (i+1) 229 s (execute backGate s) (parentTrace backGate s) := by
  simpa only [if_neg (h.nonempty hi)] using h.back_step

theorem Cursor.back_end (h : Cursor c 0 220 s) :
    Passed c 0 395 s (execute backGate s) (parentTrace backGate s) := by
  have zero : s.regs.get .r13 = 0#64 := h.index
  simpa only [if_pos zero] using h.back_step

end Crypto.Kzg.BatchInverse.X86_64
