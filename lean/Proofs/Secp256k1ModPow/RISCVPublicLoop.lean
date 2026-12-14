import Proofs.Secp256k1ModPow.RISCVCallPath
import Proofs.P256ModMul.RISCVTrace
import Proofs.X25519Invert.RISCV64PublicBoundary

namespace Crypto.Secp256k1.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (Op observations observations_append execute projectAll public_fragment)

private theorem prepare_public {s t : CPU} (site : ProductSite) (pc : s.pc = t.pc) :
    observations (prepare site.isSquare ++ [site.instruction]) s =
      observations (prepare site.isSquare ++ [site.instruction]) t := by
  cases site
  · change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 2],
        [.fetch (s.pc + 2#64 + 2#64 + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64 + 2#64 + 2#64) 4]] = _
    rw [pc]
    rfl
  · change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64) 2],
        [.fetch (s.pc + 2#64 + 2#64 + 2#64) 2], [.fetch (s.pc + 2#64 + 2#64 + 2#64 + 2#64) 4]] = _
    rw [pc]
    rfl

theorem ProductSite.public_trace {base : Addr} {s t : CPU} (site : ProductSite)
    (aPC : s.pc = base + BitVec.ofNat 64 site.offset) (bPC : t.pc = base + BitVec.ofNat 64 site.offset)
    (stack : s.reg 2 = t.reg 2) (table : s.reg 19 = t.reg 19) : site.trace s = site.trace t := by
  obtain ⟨pcA, linkA, spA, toA, lhsA, rhsA, tableA, _⟩ := site.enters s base aPC
  obtain ⟨pcB, linkB, spB, toB, lhsB, rhsB, tableB, _⟩ := site.enters t base bPC
  have shared : PublicFlow Crypto.P256.ModMul.RISCV64.initialRegisters (site.callee s) (site.callee t) := by
    refine ⟨pcA.trans pcB.symm, ?_⟩
    intro r held
    simp only [Crypto.P256.ModMul.RISCV64.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [linkA, linkB, aPC, bPC]
    · rw [spA, spB, stack]
    · rw [lhsA, lhsB, stack]
    · rw [rhsA, rhsB, stack]
    · rw [tableA, tableB, table]
    · rw [toA, toB, stack]
  unfold ProductSite.trace
  rw [prepare_public site (aPC.trans bPC.symm), Crypto.Ed25519.ScalarMul.RISCV64.public_trace shared]

private def gateEvents (pc addr : Addr) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 2], [.fetch (pc + 6#64) 2],
   [.fetch (pc + 8#64) 4, .read addr .double], [.fetch (pc + 12#64) 4],
   [.fetch (pc + 16#64) 4], [.fetch (pc + 20#64) 4]]

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3800000 in
private theorem gate_events (s : CPU) (i : Fin 256) (counter : s.reg 20 = BitVec.ofNat 64 i.val) :
    observations (examineBit ++ [skip]) s = gateEvents s.pc (exponentAddress s i) := by
  have off := exponent_offset i
  have idx : s.reg 20#5 = BitVec.ofNat 64 i.val := counter
  simp (config := {decide := true}) [examineBit, gateEvents, skip, observations, load, Crypto.X25519.Invert.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,
    exponentAddress, idx, off, BitVec.add_assoc, BitVec.add_comm]
  have offsets (a b : Addr) : a + (s.pc + b) = s.pc + (b + a) := by
    rw [BitVec.add_comm a, BitVec.add_assoc]
  simp only [offsets]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem latch_public {s t : CPU} (pc : s.pc = t.pc) : observations latch s = observations latch t := by
  change [[Access.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]] = _
  rw [pc]
  rfl

structure PublicLoop (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  exponentPointer : s.reg 18 = t.reg 18
  table : s.reg 19 = t.reg 19
  exponent : exponentValue s = exponentValue t

theorem PublicLoop.through {s t u v : CPU} (same : PublicLoop s t) (a : Pointers s u) (b : Pointers t v)
    (pc : u.pc = v.pc) (bits : exponentValue u = exponentValue s) (bits' : exponentValue v = exponentValue t) :
    PublicLoop u v :=
  ⟨pc, a.stack.trans (same.stack.trans b.stack.symm),
    a.exponent.trans (same.exponentPointer.trans b.exponent.symm),
    a.table.trans (same.table.trans b.table.symm), bits.trans (same.exponent.trans bits'.symm)⟩

attribute [local irreducible] ProductSite.out savedSquare gate in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 600000 in
theorem products_public {base : Addr} (align : base.toNat % 2 = 0) {s t : CPU} (same : PublicLoop s t) (i : Fin 256)
    (pc : s.pc = base + 86#64) (aCount : s.reg 20 = BitVec.ofNat 64 i.val) (bCount : t.reg 20 = BitVec.ofNat 64 i.val)
    (aReady : RoundReady s) (bReady : RoundReady t) :
    productTrace s = productTrace t := by
  let a := savedSquare (ProductSite.square.out s)
  let b := savedSquare (ProductSite.square.out t)
  have pc' := same.pc.symm.trans pc
  have aSq := ProductSite.square.product_effect pc aReady (ProductSite.square.aligned_return align pc)
  have bSq := ProductSite.square.product_effect pc' bReady (ProductSite.square.aligned_return align pc')
  have sqEvents := ProductSite.square.public_trace pc pc' same.stack same.table
  have shared : PublicFlow [2] (ProductSite.square.out s) (ProductSite.square.out t) := by
    refine ⟨aSq.pc.trans ((congrArg (fun p => p + 12#64) same.pc).trans bSq.pc.symm), ?_⟩
    intro r h
    have hr : r = 2 := List.mem_singleton.mp h
    subst r
    exact aSq.stack.trans (same.stack.trans bSq.stack.symm)
  have cert : ((projectAll saveSquare).bind fun ops => publicPath ops [2]).isSome = true := by decide +kernel
  obtain ⟨_, valid⟩ := Option.isSome_iff_exists.mp cert
  have copied := (public_fragment shared valid).1
  have aSq := aSq.completed aReady
  have bSq := bSq.completed bReady
  have twin := same.through aSq.pointers bSq.pointers
    (aSq.pc.trans ((congrArg (fun p => p + 28#64) same.pc).trans bSq.pc.symm))
    aSq.inputs.exponent bSq.inputs.exponent
  have aIndex := aSq.counter.trans aCount
  have bIndex := bSq.counter.trans bCount
  have gateEq : observations (examineBit ++ [skip]) a = observations (examineBit ++ [skip]) b := by
    rw [gate_events a i aIndex, gate_events b i bIndex, twin.pc, exponentAddress, exponentAddress, twin.exponentPointer]
  have choose : bitTaken a = bitTaken b := by
    rw [bit_taken_eq a i aIndex, bit_taken_eq b i bIndex, twin.exponent]
  change (ProductSite.square.trace s ++ observations saveSquare (ProductSite.square.out s) ++ observations (examineBit ++ [skip]) a) ++
    (if bitTaken a then ProductSite.multiply.trace (gate a) else []) =
    (ProductSite.square.trace t ++ observations saveSquare (ProductSite.square.out t) ++ observations (examineBit ++ [skip]) b) ++
    (if bitTaken b then ProductSite.multiply.trace (gate b) else [])
  rw [sqEvents, copied, gateEq, ← choose]
  by_cases take : bitTaken a = true
  · have next (state : CPU) (atGate : state.pc = base + 114#64) (idx : state.reg 20 = BitVec.ofNat 64 i.val)
        (taken : bitTaken state = true) :
        (gate state).pc = base + BitVec.ofNat 64 ProductSite.multiply.offset ∧
          (gate state).reg 2 = state.reg 2 ∧ (gate state).reg 19 = state.reg 19 := by
      obtain ⟨branch, _, registers⟩ := gate_effect state i idx
      have positive : (state.mem.read64 (exponentAddress state i)).getLsbD (i.val % 64) = true := by
        have fits : i.val < 2 ^ 64 := by have := i.isLt; omega
        unfold bitTaken at taken
        rw [idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at taken
        exact taken
      refine ⟨?_, registers _ (by decide), registers _ (by decide)⟩
      rw [branch, if_pos positive, atGate, BitVec.add_assoc]
      rfl
    have location : a.pc = base + 114#64 := by rw [aSq.pc, pc, BitVec.add_assoc]; rfl
    obtain ⟨pa, sa, ta⟩ := next a location aIndex take
    obtain ⟨pb, sb, tb⟩ := next b (twin.pc.symm.trans location) bIndex (choose.symm.trans take)
    rw [if_pos take, if_pos take, ProductSite.multiply.public_trace pa pb
      (sa.trans (twin.stack.trans sb.symm)) (ta.trans (twin.table.trans tb.symm))]
  · rw [if_neg take, if_neg take]

theorem cycle_public {base : Addr} (align : base.toNat % 2 = 0) {s t : CPU} (same : PublicLoop s t) (i : Fin 256)
    (pc : s.pc = base + 86#64) (aCount : s.reg 20 = BitVec.ofNat 64 i.val) (bCount : t.reg 20 = BitVec.ofNat 64 i.val)
    (aReady : RoundReady s) (bReady : RoundReady t) :
    cycleTrace s = cycleTrace t ∧ PublicLoop (cycle s) (cycle t) := by
  have pc' := same.pc.symm.trans pc
  have a := (products_effect align s i pc aCount aReady).1
  have b := (products_effect align t i pc' bCount bReady).1
  have front := products_public align same i pc aCount bCount aReady bReady
  have latchPC : (products s).pc = (products t).pc := by rw [a.pc, b.pc, same.pc]
  have x := cycle_effect align s i pc aCount aReady
  have y := cycle_effect align t i pc' bCount bReady
  exact ⟨congrArg₂ List.append front (latch_public latchPC),
    same.through x.pointers y.pointers (by rw [x.pc, y.pc, same.pc]) x.bits y.bits⟩

attribute [local irreducible] cycle cycleTrace in
theorem loop_public {base : Addr} (align : base.toNat % 2 = 0) (n : Nat) (s t : CPU) (fits : n ≤ 256)
    (same : PublicLoop s t) (pc : 0 < n → s.pc = base + 86#64)
    (aCount : 0 < n → s.reg 20 = BitVec.ofNat 64 (n - 1)) (bCount : 0 < n → t.reg 20 = BitVec.ofNat 64 (n - 1))
    (aReady : RoundReady s) (bReady : RoundReady t) : loopTrace n s = loopTrace n t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    have top := pc (Nat.succ_pos n)
    have ca := aCount (Nat.succ_pos n)
    have cb := bCount (Nat.succ_pos n)
    have a := cycle_effect align s i top ca aReady
    have b := cycle_effect align t i (same.pc.symm.trans top) cb bReady
    obtain ⟨front, stable⟩ := cycle_public align same i top ca cb aReady bReady
    have following (more : 0 < n) : (cycle s).pc = base + 86#64 := by rw [a.pc, if_pos more]; exact top
    have left (more : 0 < n) : (cycle s).reg 20 = BitVec.ofNat 64 (n - 1) := a.index.trans (Crypto.P256.ModPow.next_index n more)
    have right (more : 0 < n) : (cycle t).reg 20 = BitVec.ofNat 64 (n - 1) := b.index.trans (Crypto.P256.ModPow.next_index n more)
    exact congrArg₂ List.append front (ih (cycle s) (cycle t) (by omega) stable following left right a.ready b.ready)

end Crypto.Secp256k1.ModPow.RISCV64
