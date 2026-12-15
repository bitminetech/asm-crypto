import Proofs.BlsEthAggregatePubkeys.RISCVEntry

namespace Crypto.BlsEthAggregatePubkeys.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsKeyValidatePoint.RISCV64 (subgroup_static_independent)
open Crypto.BlsG1AddAffine.RISCV64 (extent poolRegion)
set_option maxRecDepth 3600
set_option maxHeartbeats 700000

structure SamePublic (a b : CPU) : Prop where
  pc : a.pc = b.pc
  stack : a.reg 2#5 = b.reg 2#5
  input : a.reg 10#5 = b.reg 10#5
  dest : a.reg 11#5 = b.reg 11#5
  layout : header a = header b
  keys : list a = list b
  link : a.reg 1#5 = b.reg 1#5

variable {s b : Session} {t u : Position}

theorem Arrived.headerEq (h : Arrived s t) : BlsAggregateKeys.RISCV64.header t.cpu = header s.cpu := by
  unfold BlsAggregateKeys.RISCV64.header BlsAggregateKeys.RISCV64.listBase
  rw [h.input]
  exact s.res.inputValid.read_eq (fun p hit => h.active.static p (.inr (.inr hit)))

theorem Arrived.listEq (h : Arrived s t) : BlsAggregateKeys.RISCV64.list t.cpu = list s.cpu := by
  rw [BlsAggregateKeys.RISCV64.list,h.headerEq]
  exact s.res.inputValid.keys_eq (fun p hit => h.active.static p (.inr (.inr hit)))

theorem Arrived.public (h : Arrived s t) (g : Arrived b u) (same : SamePublic s.cpu b.cpu) :
    BlsAggregateKeys.RISCV64.Public t.cpu u.cpu := by
  have lo : (layoutAt s.cpu).low = (layoutAt b.cpu).low := congrArg (· - 256#64) same.stack
  exact ⟨by rw [h.pc,g.pc,same.pc],by rw [h.stack,g.stack,lo],h.input.trans (same.input.trans g.input.symm),
    h.point.trans (lo.trans g.point.symm),h.headerEq.trans (same.layout.trans g.headerEq.symm),
    h.listEq.trans (same.keys.trans g.listEq.symm),by rw [h.link,g.link,same.pc]⟩

theorem Arrived.pos (h : Arrived s t) : t.cpu.pc = (childAt s.cpu).pc := h.pc

theorem Arrived.sp (h : Arrived s t) : t.cpu.reg 2#5 = (childAt s.cpu).reg 2#5 := by
  rw [h.stack]
  rw [child_registers];simp [Crypto.RISCV64.reg_put]


open Crypto.RISCV64 (Memory)

theorem readRegs (a : Addr) (v : Vector Addr 32) (m : Arm64.Memory) :
  (CPU.mk a v m).mem = m := rfl
theorem child_mem (x : CPU) : (childAt x).mem = x.mem :=
  readRegs (aggregateBase x.pc) (childRegisters x (layoutAt x).low (Child.aggregate.link x.pc)) x.mem
theorem child_input (s : CPU) : (childAt s).reg 10#5 = s.reg 10#5 := by
  rw [child_registers];simp [Crypto.RISCV64.reg_put]
theorem child_shape (s : CPU) : BlsAggregateKeys.RISCV64.header (childAt s) = header s :=
  congrArg₂ BlsAggregateKeys.Header.read (child_mem s) (child_input s)

theorem Arrived.shape (h : Arrived s t) :
    BlsAggregateKeys.RISCV64.header t.cpu = BlsAggregateKeys.RISCV64.header (childAt s.cpu) :=
  h.headerEq.trans (child_shape s.cpu).symm

theorem Arrived.dest (h : Arrived s t) :
    BlsAggregateKeys.RISCV64.output t.cpu = BlsAggregateKeys.RISCV64.output (childAt s.cpu) := by
  rw [BlsAggregateKeys.RISCV64.output,h.point]
  rw [BlsAggregateKeys.RISCV64.output,child_registers];simp [Crypto.RISCV64.reg_put]

theorem Arrived.area (h : Arrived s t) :
    BlsAggregateKeys.RISCV64.fullStack t.cpu = (layoutAt s.cpu).part 0 3264 := by
  rw [BlsAggregateKeys.RISCV64.fullStack,h.stack]
  unfold Stack.part Stack.area Stack.bytes Stack.low layoutAt Crypto.HMACSHA256.regionSlice
    Crypto.HMACSHA256.stackRegion
  congr 1
  bv_omega

theorem Arrived.acc (h : Arrived s t) :
    BlsAggregateKeys.RISCV64.output t.cpu = (layoutAt s.cpu).part 3264 144 := by
  rw [BlsAggregateKeys.RISCV64.output,h.point]
  exact (layoutAt s.cpu).accumulator_eq.symm

theorem Arrived.exclusive (h : Arrived s t) (p : Addr)
    (hit : (BlsAggregateKeys.RISCV64.sc t.cpu).exclusive p) : (layoutAt s.cpu).area.Contains p := by
  rcases hit with x|x
  · rw [h.area] at x
    exact s.res.good.inside 0 3264 (by change _ ≤ 3520;decide) p x
  · rw [h.acc] at x
    exact s.res.good.inside 3264 144 (by change _ ≤ 3520;decide) p x

theorem Arrived.avoids (h : Arrived s t) (p : Addr)
    (hit : (slots s.cpu).Contains p) : ¬(BlsAggregateKeys.RISCV64.sc t.cpu).exclusive p := by
  rw [← s.saved_eq] at hit
  have fits : 3408+112 ≤ (layoutAt s.cpu).bytes := by change _ ≤ 3520;decide
  rintro (x|x)
  · rw [h.area] at x
    exact s.res.good.separate 0 3264 _ _ (by decide) fits p ⟨x,hit⟩
  · rw [h.acc] at x
    exact s.res.good.separate 3264 144 _ _ (by decide) fits p ⟨x,hit⟩

theorem Arrived.addr (h : Arrived s t) (j : BlsG1AddAffine.RISCV64.Image) :
    j.addr (BlsAggregateKeys.RISCV64.anchor t.cpu) = j.addr (BlsAggregateKeys.RISCV64.anchor (childAt s.cpu)) := by
  cases j <;> simp only [BlsG1AddAffine.RISCV64.Image.addr,BlsAggregateKeys.RISCV64.anchor,
    BlsAggregateKeys.RISCV64.addAnchor,h.pos]

theorem Arrived.pool (h : Arrived s t) (op) :
    poolRegion (BlsAggregateKeys.RISCV64.anchor t.cpu) op =
      poolRegion (BlsAggregateKeys.RISCV64.anchor (childAt s.cpu)) op := by
  cases op <;> simp only [poolRegion,BlsAggregateKeys.RISCV64.anchor,BlsAggregateKeys.RISCV64.addAnchor,h.pos]

theorem Arrived.shared (h : Arrived s t) (p : Addr) (hit : (BlsAggregateKeys.RISCV64.sc t.cpu).shared p) :
    (sc s.cpu).shared p := by
  apply Or.inr
  apply Or.inl
  rcases hit with (w | (⟨j,x⟩|⟨op,x⟩|c)) | w | f | g | i
  · rw [h.pos] at w;exact .inl (.inl w)
  · change (extent (BlsAggregateKeys.RISCV64.anchor t.cpu) j).Contains p at x
    rw [extent,h.addr] at x;exact .inl (.inr (.inl ⟨j,x⟩))
  · change (poolRegion (BlsAggregateKeys.RISCV64.anchor t.cpu) op).Contains p at x
    rw [h.pool] at x;exact .inl (.inr (.inr (.inl ⟨op,x⟩)))
  · rw [h.pos] at c;exact .inl (.inr (.inr (.inr c)))
  · rw [h.pos] at w;exact .inr (.inl w)
  · rw [h.pos] at f;exact .inr (.inr (.inl f))
  · rw [h.pos] at g;exact .inr (.inr (.inr (.inl ((subgroup_static_independent _ _ _ p).mp g))))
  · rw [h.shape] at i;exact .inr (.inr (.inr (.inr i)))

theorem Arrived.protected (h : Arrived s t) (p : Addr) (hit : (BlsAggregateKeys.RISCV64.sc t.cpu).protected p) :
    (sc s.cpu).protected p :=
  hit.elim (fun x => .inl (h.shared p x)) (fun x => .inr (.inl (h.exclusive p x)))

end Crypto.BlsEthAggregatePubkeys.RISCV64
