import Proofs.BlsAggregateKeys.RISCVValidate

namespace Crypto.BlsAggregateKeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.BlsG1Double (pointValue coordinates readPoint onCurve)
open Crypto.BlsG1AddAffine (inputRegion readAffine)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey BlsError)

set_option maxRecDepth 22000
set_option maxHeartbeats 5800000

structure Accepted (s : Session) (i : Nat) (p q : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc + 144#64
  regs : Registers s.cpu i t.cpu
  point : readAffine t.cpu.mem ((layoutAt s.cpu).low + 144#64) = xy q
  value : pointValue t.cpu.mem (layoutAt s.cpu).low = coordinates p

structure Adding (s : Session) (i : Nat) (k : BLSPubkey) (p q : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = addBase s.cpu.pc
  link : t.cpu.reg 1#5 = s.cpu.pc + 154#64
  regs : Registers s.cpu i t.cpu
  areas : AddRegions (layoutAt s.cpu) 240 (addStack s.cpu) (BlsG1AddAffine.RISCV64.layout t.cpu)
  operands : Operands (BlsG1AddAffine.RISCV64.layout t.cpu) t.cpu.mem p k q

structure Added (s : Session) (i : Nat) (p : G1 Fp) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc + 154#64
  regs : Registers s.cpu i t.cpu
  value : pointValue t.cpu.mem ((layoutAt s.cpu).low + 240#64) = coordinates p

structure Returning (s : Session) (status : Addr) (t : Position) : Prop where
  active : Active s t
  pc : t.cpu.pc = s.cpu.pc + 208#64
  statusEq : t.cpu.reg 10#5 = status

variable {s b : Session} {t u x : Position} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

private theorem affine_agree {m n : Arm64.Memory} {ptr : Addr}
    (v : (⟨ptr,96⟩ : Region).Valid)
    (eq : ∀ p, (⟨ptr,96⟩ : Region).Contains p → m.cells p = n.cells p) :
    readAffine m ptr = readAffine n ptr := by
  have x := words_of_same_cells _ v (by change 48 ≤ 96;decide) eq
  have fits : 48+48 ≤ (⟨ptr,96⟩ : Region).bytes := by change 48+48 ≤ 96; decide
  have y := words_of_same_cells _ (regionSlice_valid _ _ _ v fits) (by exact Nat.le_refl _)
    (fun p h => eq p (regionSlice_inside _ _ _ v fits p h))
  unfold readAffine
  change BlsFpNeg.ARM64.readWords m ptr = BlsFpNeg.ARM64.readWords n ptr at x
  change BlsFpNeg.ARM64.readWords m (ptr+48) = BlsFpNeg.ARM64.readWords n (ptr+48) at y
  rw [x,y]

theorem Visible.affine {z : CPU} (vis : Visible s z u) (mem : z.mem = (localCPU s t).mem) :
    readAffine u.cpu.mem ((layoutAt s.cpu).low+144#64) =
    readAffine t.cpu.mem ((layoutAt s.cpu).low+144#64) := by
  have facts := s.res.placed.good.window 144 96 (by decide)
  exact affine_agree facts.1 (fun p h => vis.cells mem p (s.workspace _ (facts.2 _ h)))

structure Gated (s : Session) (i : Nat) (k : BLSPubkey) (p : G1 Fp) (u : Position) : Prop where
  reject : ∀ {e}, G1.keyValidatePoint k = .error e → Returning s 5#64 u
  accept : ∀ {q}, G1.keyValidatePoint k = .ok q → Accepted s i p q u

theorem Validated.gated (r : Validated s i k p t) :
    ∃ u, Route s t (observations gate (localCPU s t)) u ∧ Gated s i k p u := by
  have run := r.active.running
  obtain ⟨u,path,v⟩ := run.retire (gate_path s.cpu (localCPU s t) run.loaded run.exec r.pc)
  have z := branch (localCPU s t)
  have reg (j) : u.cpu.reg j = t.cpu.reg j := by
    rw [← v.reg,CPU.reg,z.regs];rfl
  have active := r.active.next path v (by rw [CPU.reg,z.regs];rfl) z.mem
  have pc := v.pc.symm.trans z.pc
  rw [local_reg,local_pc,r.pc,show (10 : BitVec 5) = 10#5 from rfl,r.status] at pc
  refine ⟨u,path,?_,?_⟩
  · intro e bad
    refine ⟨active,?_,(reg _).trans (r.status.trans (rejected bad).2)⟩
    rw [pc,(rejected bad).2,if_neg (by decide : (5#64) ≠ 0#64),BitVec.add_assoc];rfl
  · intro q valid
    refine ⟨active,?_,⟨(reg _).trans r.regs.output,(reg _).trans r.regs.key,(reg _).trans r.regs.count⟩,
      (v.affine z.mem).trans (affine_of_point (r.point _ (checked valid).1)),(v.point z.mem).trans r.value⟩
    rw [pc,(checked valid).2,if_pos rfl,BitVec.add_assoc];rfl

theorem Accepted.add (r : Accepted s i p q t) (curve : onCurve p)
    (good : G1.keyValidatePoint k = .ok q) :
    ∃ u, Route s t (addTrace (localCPU s t)) u ∧ Adding s i k p q u := by
  have run := r.active.running
  obtain ⟨u,path,v⟩ := run.retire (add_path s.cpu (localCPU s t) r.pc run.loaded run.exec)
  obtain ⟨pc,lr,sp,src,dst,res,out,key,num,mem⟩ := add_entry s.cpu.pc (localCPU s t) r.pc
  have lo : (localCPU s t).reg 2#5 = (layoutAt s.cpu).low := r.active.stack
  have areas := add_regions s.cpu s.res.placed.good (BlsG1AddAffine.RISCV64.layout u.cpu)
    ((v.reg 10#5).symm.trans (src.trans lo))
    ((v.reg 11#5).symm.trans (dst.trans (congrArg (· + 144#64) lo)))
    ((v.reg 12#5).symm.trans (res.trans (congrArg (· + 240#64) lo)))
  refine ⟨u,path,r.active.next path v sp mem,v.pc.symm.trans pc,(v.reg _).symm.trans lr,
    ⟨(v.reg _).symm.trans (out.trans r.regs.output),(v.reg _).symm.trans (key.trans r.regs.key),
      (v.reg _).symm.trans (num.trans r.regs.count)⟩,areas,⟨curve,good,?_,?_⟩⟩
  · rw [areas.first,v.point mem];exact r.value
  · rw [areas.second,v.affine mem];exact r.point

end Crypto.BlsAggregateKeys.RISCV64
