import Proofs.KzgRootsOfUnity.X86Prepare

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow (ExponentWords)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Setup {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 1100 ∧ LinkedReplay base c.authority s events out
  pc : out.rip = base + 0x65#64
  stack : out.regs.get .rsp = locals s
  table : out.regs.get .rbx = s.regs.get .rdi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  value : (readLimbs out.mem (locals s + 32#64)).value = encodeValue generator
  live : out.ms = none
  saves : ∀ p, (savedArea s).Contains p →
    out.mem.read p = (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).mem.read p
  exponentWords : ∀ i : Fin 4, out.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) =
    (ExponentWords.ofNat (exponent order)).word i.val

structure SetupTrace {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  trace : ∃ start, Prepared c start ∧
    ∃ native : Crypto.Kzg.FrFromU64.X86_64.Invocation (fromU64Base base),
      native.cpu = start ∧
      ∃ early middle late, Crypto.Kzg.FrFromU64.X86_64.Path native early middle late ∧
        LinkedReplay base c.authority s
          (preparationEvents s ++ (early ++ Crypto.Kzg.FrFromU64.X86_64.edgeEvents native.cpu ++ middle ++ late)) out

theorem setup_with_trace {base : Val} {s : Cpu} {k : Nat} (c : Invocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) :
    ∃ out, Setup c out ∧ SetupTrace c out := by
  obtain ⟨native, ready⟩ := prepare_exponent c lower upper
  obtain ⟨_, beforeBound, before⟩ := ready.path
  obtain ⟨callee, cpuEq, authEq⟩ := generator_invocation c before ready.arguments
  have proof := generate callee (by rw [cpuEq]; exact ready.arguments.seven)
  rw [cpuEq, authEq] at proof
  obtain ⟨_, afterBound, after⟩ := proof.path
  obtain ⟨early, middle, late, child⟩ := callee.path
  have childPath := of_generator child.linked
  let events := early ++ Crypto.Kzg.FrFromU64.X86_64.edgeEvents callee.cpu ++ middle ++ late
  have replay : LinkedReplay base callee.authority callee.cpu events (Crypto.Kzg.FrFromU64.X86_64.finished callee.cpu) := childPath
  have adjusted : LinkedReplay base (restrict c.authority (Crypto.Kzg.FrFromU64.X86_64.scope (fromU64Base base) native))
      native events (Crypto.Kzg.FrFromU64.X86_64.finished native) := by
    rwa [cpuEq, authEq] at replay
  have exactTrace : SetupTrace c (Crypto.Kzg.FrFromU64.X86_64.finished native) :=
    ⟨native, ready, callee, cpuEq, early, middle, late, child, ready.exactTrace.append adjusted.widen⟩
  have original : (Crypto.Kzg.FrFromU64.X86_64.stack native) = childStack s := ready.arguments.stack
  refine ⟨_, ⟨⟨_, by simp only [List.length_append]; omega, before.append after.widen⟩, proof.returns.trans ready.arguments.link, ?_,
    (proof.saved 0).trans ready.table, (proof.saved 1).trans ready.orderReg, ?_, proof.live, ?_, ?_⟩, exactTrace⟩
  · rw [proof.stack, original, childStack, BitVec.sub_add_cancel]
  · rw [← ready.arguments.output]
    exact proof.value
  · intro p member
    refine (after.keeps_unwritable p ?_).trans (ready.saves p member)
    intro writes
    rcases writes.2 with hit | hit
    · rw [generator_owned_slice ready.arguments.stack] at hit
      exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 32 + 136 ≤ 248; decide)
        (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
    · change (⟨native.regs.get .rdi, 32⟩ : Region).Contains p at hit
      rw [ready.arguments.output, point_slice] at hit
      exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 208 + 32 ≤ 248; decide)
        (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
  · intro i
    have frame := generator_owned_slice ready.arguments.stack
    have output : Crypto.Kzg.FrFromU64.X86_64.outputRegion native = regionSlice (stackArea s) 208 32 := by
      change (⟨native.regs.get .rdi, 32⟩ : Region) = _
      rw [ready.arguments.output, point_slice]
    let exp : Region := regionSlice (stackArea s) 176 32
    have expValid : exp.Valid := regionSlice_valid _ _ _ c.stackValid (by change 176 + 32 ≤ 296; decide)
    have baseEq : locals s = exp.base := congrArg Region.base (exponent_slice s)
    have kept : (Crypto.Kzg.FrFromU64.X86_64.finished native).mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) =
        native.mem.readSize .q (locals s + BitVec.ofNat 64 (8 * i.val)) := by
      apply Mem.readN_congr _ _ _ 8
      intro j inside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, baseEq]
      let p := exp.base + BitVec.ofNat 64 (8 * i.val + j)
      have inExp : exp.Contains p := caller_region_contains_offset _ expValid _ (by
        change 8 * i.val + j < 32
        have := i.isLt
        omega)
      apply after.keeps_unwritable
      intro writes
      rcases writes.2 with stack | dest
      · rw [frame] at stack
        exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 32 + 136 ≤ 176; decide)
          (by change 176 + 32 ≤ 296; decide) p ⟨stack, inExp⟩
      · rw [output] at dest
        exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 176 + 32 ≤ 208; decide)
          (by change 208 + 32 ≤ 296; decide) p ⟨inExp, dest⟩
    exact kept.trans (ready.exponentWords i)

theorem setup {base : Val} {s : Cpu} {k : Nat} (c : Invocation base s (2 ^ k))
    (lower : 1 ≤ k) (upper : k ≤ 32) : ∃ out, Setup c out := by
  obtain ⟨out, fact, _⟩ := setup_with_trace c lower upper
  exact ⟨out, fact⟩

theorem setup_paired {base : Val} {s t u v : Cpu} {order : Nat}
    {a : Invocation base s order} {b : Invocation base t order}
    (left : SetupTrace a u) (right : SetupTrace b v) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events : List Event, LinkedReplay base a.authority s events u ∧ LinkedReplay base b.authority t events v := by
  obtain ⟨startA, prepA, calleeA, cpuA, ea, ma, la, ranA, pathA⟩ := left.trace
  obtain ⟨startB, prepB, calleeB, cpuB, eb, mb, lb, ranB, pathB⟩ := right.trace
  have valuesA := prepA.arguments
  have valuesB := prepB.arguments
  have slot : childStack s = childStack t := by unfold childStack locals; rw [sp]
  have area : locals s = locals t := congrArg (· - 120#64) sp
  have same : Crypto.Kzg.FrFromU64.X86_64.SamePublic calleeA calleeB := by
    unfold Crypto.Kzg.FrFromU64.X86_64.SamePublic
    rw [cpuA, cpuB]
    exact ⟨valuesA.stack.trans (slot.trans valuesB.stack.symm),
      valuesA.output.trans ((congrArg (· + 32#64) area).trans valuesB.output.symm),
      valuesA.link.trans valuesB.link.symm⟩
  have heads := preparation_events_public a.live b.live (a.pc.trans b.pc.symm) sp prepA.publicFacts prepB.publicFacts
  have tail := Crypto.Kzg.FrFromU64.X86_64.public_trace same ranA ranB
  rw [← heads, ← tail] at pathB
  exact ⟨_, pathA, pathB⟩

end Crypto.Kzg.RootsOfUnity.X86_64
