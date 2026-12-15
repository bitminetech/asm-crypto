import Proofs.BlsAggregateKeys.RISCVBoundary
import Proofs.BlsAggregateKeys.RISCVSpace

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_mem)
open Crypto.BlsFp2Mul (read_field_agree fieldValue)
open EthLib.Cryptography.Bls (G1 Fp)

set_option maxRecDepth 19000
set_option maxHeartbeats 4700000
variable {s : Session} {t : Position}

theorem Running.one (a : Running s t) :
    literal (localCPU s t).mem (oneLiteral s.cpu.pc).base := by
  simp only [literal,localCPU,view_mem,fieldValue,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]
  refine Eq.trans ?_ s.res.one
  apply congrArg Crypto.BlsFpNeg.Words.value
  exact read_field_agree _ s.res.placed.poolValid (fun p h => a.static p (.inl (.inr (.inr (.inr h)))))

theorem Running.readOne (a : Running s t) :
    Read (localCPU s t) (s.cpu.pc+24208#64) 6 := by
  intro i hi
  exact a.readShared s.res.placed.pool s.res.placed.poolAligned
    (fun _ h => .inl (.inr (.inr (.inr h)))) s.res.pool
    (8 * i) (by simp) (by change 8 * i+8 ≤ 48;omega)

theorem Running.writeSix (a : Running s t) (j : Nat) (hj : j ≤ 12) :
    Write (localCPU s t) ((layoutAt s.cpu).low + BitVec.ofNat 64 (8*j)) 6 := by
  intro i hi
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]
  exact a.accWrite _ (by omega)

theorem CapturedAt.empty (c : CapturedAt s t) (empty : (header s.cpu).count = 0) :
    ∃ u, Route s t (observations emptyList (localCPU s t)) u ∧ Returning s 9#64 u := by
  have a := c.active.running
  have pc : (localCPU s t).pc = s.cpu.pc + 238#64 := by rw [local_pc,c.pc,if_pos empty]
  obtain ⟨u,r,v⟩ := a.retire (fragment_replay (fragments s.cpu).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    pc a.loaded a.exec (empty_grants _))
  obtain ⟨st,sp,mem,loc⟩ := empty_effect (localCPU s t)
  refine ⟨u,r,c.active.next r v sp mem,v.pc.symm.trans (loc.trans ?_),(v.reg _).symm.trans st⟩
  rw [pc];bv_omega

theorem CapturedAt.start (c : CapturedAt s t) (nz : (header s.cpu).count ≠ 0) :
    ∃ u, Route s t (initTrace (localCPU s t)) u ∧ Ready s 0 (list s.cpu) G1.zero u := by
  let z := localCPU s t
  have a := c.active.running
  have pc : z.pc = s.cpu.pc + 44#64 := by rw [show z = localCPU s t from rfl,local_pc,c.pc,if_neg nz]
  have lo : z.reg 2#5 = (layoutAt s.cpu).low := c.active.stack
  have v := s.res.placed
  have space : InitSpace (z.reg 2#5) (s.cpu.pc+24208#64) := by
    rw [lo]; exact init_space (f := layoutAt s.cpu) (h := header s.cpu) (out := output s.cpu) (one := oneLiteral s.cpu.pc) v
  have path := init_path s.cpu z a.loaded a.exec pc space a.readOne
    (by rw [lo];exact fun i h => a.accWrite i (by omega))
    (by rw [lo];exact a.writeSix 6 (by decide))
    (by rw [lo];exact a.writeSix 12 (by decide))
  obtain ⟨u,r,vis⟩ := a.retire path
  obtain ⟨mem,stack,loc,out,key,num⟩ := prepare_effect z _ pc space
  rw [lo] at mem
  refine ⟨u,r,⟨a.next r,(vis.reg _).symm.trans (stack.trans c.active.stack),?_⟩,
    vis.pc.symm.trans loc,⟨(vis.reg _).symm.trans (out.trans c.dest),
    (vis.reg _).symm.trans (key.trans ?_), (vis.reg _).symm.trans (num.trans c.count)⟩,
    List.drop_zero,?_⟩
  · intro x h
    rw [← vis.owned _ h.1,mem,install_outside _ _ _ v.acc.1 x (fun hit => h.2.2 (v.good.acc_inside _ hit))]
    exact (local_owned _ _ _ h.1).trans (c.active.memory x h)
  · change t.cpu.reg 19#5 + t.cpu.reg 9#5 = _
    rw [c.offset,c.source,BitVec.add_comm]
    simp only [Header.slot,Crypto.HMACSHA256.regionSlice,Header.region,Nat.mul_zero,Nat.add_zero]
    rfl
  · refine (point_agrees _ _ _ v.acc.1 (fun x h => (vis.owned x (s.acc _ h)).symm)).trans ?_
    rw [mem]
    exact installed v.acc.1 v.poolValid v.acc.2 a.one

end Crypto.BlsAggregateKeys.RISCV64
