import Proofs.KzgRootsOfUnity.X86PowerInvoke
import Proofs.KzgRootsOfUnity.ExponentValue

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event read64_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.Kzg.FrInverse (encodeValue decode_encodeValue)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

structure RootValue {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (out : Cpu) : Prop where
  path : ∃ events : List Event, events.length ≤ 1110 + Crypto.Kzg.FrPow.X86_64.stepBound ∧ LinkedReplay base c.authority s events out
  pc : out.rip = base + 0x78#64
  stack : out.regs.get .rsp = locals s
  table : out.regs.get .rbx = s.regs.get .rdi
  orderReg : out.regs.get .rbp = BitVec.ofNat 64 order
  value : (readLimbs out.mem (locals s + 32#64)).value = encodeValue (root order)
  live : out.ms = none
  saves : ∀ p, (savedArea s).Contains p →
    out.mem.read p = (Crypto.Kzg.FrInverse.X86_64.afterPowerFrame s).mem.read p

private theorem point_after_link (m : Mem) (sp link : Val) :
    readLimbs (m.writeSize .q (sp - 8#64) link) (sp + 32#64) = readLimbs m (sp + 32#64) := by
  have same (off : Nat) (fits : off < 32) :
      (m.writeSize .q (sp - 8#64) link).readSize .q (sp + 32#64 + BitVec.ofNat 64 off) =
        m.readSize .q (sp + 32#64 + BitVec.ofNat 64 off) := by
    have place : sp + 32#64 + BitVec.ofNat 64 off = (sp - 8#64) + BitVec.ofNat 64 (40 + off) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      change _ = (sp - 8#64 + 40#64) + _
      rw [show (40#64 : Val) = 8#64 + 32#64 by rfl, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [place]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      word_separate m (sp - 8#64) link (40 + off) 0 (by omega) (.inr (by omega))
  have lo : (m.writeSize .q (sp - 8#64) link).readSize .q (sp + 32#64) = m.readSize .q (sp + 32#64) := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same 0 (by decide)
  simp only [readLimbs, ← byteView_read64, lo, same 8 (by decide), same 16 (by decide), same 24 (by decide)]

private theorem point_exponent {s t : Cpu} {base : Val} {order : Nat}
    (args : PowerArgs s t base order) :
    (Crypto.Kzg.FrPow.X86_64.exponentAt t).value = exponent order := by
  apply exponent_value_eq
  · exact (readLimbs t.mem (Crypto.Kzg.FrPow.X86_64.exponentArea t).base).value_lt
  · intro i within
    have word := Crypto.Kzg.FrPow.X86_64.exponent_at_word t ⟨i, within⟩
    change t.mem.readSize .q (t.regs.get .rdx + BitVec.ofNat 64 (8 * i)) = _ at word
    rw [args.expPtr] at word
    exact word.symm.trans (args.words ⟨i, within⟩)

private theorem point_answer {s t : Cpu} {base : Val} {order : Nat}
    (args : PowerArgs s t base order) :
    Crypto.Kzg.FrPow.X86_64.answer t = encodeValue (root order) := by
  rw [Crypto.Kzg.FrPow.X86_64.answer, point_exponent args, Crypto.Kzg.FrPow.X86_64.originalFr]
  change encodeValue (EthLib.Cryptography.Bls.Fr.powNat
    (Crypto.Kzg.FrInverse.decodeValue (readLimbs t.mem (t.regs.get .rsi)).value) (exponent order)) = _
  rw [args.input, args.value, decode_encodeValue]
  rfl

private theorem output_live {base : Val} (c : Crypto.Kzg.FrPow.X86_64.Invocation base) :
    (Crypto.Kzg.FrPow.X86_64.serial c.cpu).ms = none := by
  have facts := Crypto.Kzg.FrInverse.X86_64.execute_return (Crypto.Kzg.FrPow.X86_64.outputCopied c.cpu)
    72#64 c.output_regs.2.2 (c.return_link.symm ▸ c.returnTarget)
  exact facts.2.2.2.1

def powerCode := preparePower ++ [nearCall x86PowerDelta x86PowerCall]

theorem power_call_public {s t : Cpu} (pc : s.rip = t.rip)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents powerCode s = publicEvents powerCode t := by
  have sa := power_args s ls
  have ta := power_args t lt
  have a : (execute preparePower s).ms = none := sa ▸ ls
  have b : (execute preparePower t).ms = none := ta ▸ lt
  have head := pure_observe (ops := preparePower) (s := s) (t := t) (by
    intro i h u
    simp only [preparePower, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> rfl) (by decide) pc a b
  have frontPC : (execute preparePower s).rip = (execute preparePower t).rip := by
    rw [sa, ta]; exact congrArg (· + 14#64) pc
  have frontSP : (execute preparePower s).regs.get .rsp = (execute preparePower t).regs.get .rsp := by
    rw [sa, ta]
    simpa (config := {decide := true}) [Regs.get_set_ne] using stack
  unfold powerCode
  rw [publicEvents_append, publicEvents_append, head, call_events _ _ frontPC frontSP]

structure PowerSegment {base : Val} {s : Cpu} {order : Nat} (c : Invocation base s order) (g u : Cpu) : Prop where
  path : LinkedReplay base c.authority g
    (publicEvents powerCode g ++ Crypto.Kzg.FrPow.X86_64.serialEvents (execute powerCode g)) u
  args : PowerArgs s (execute powerCode g) base order
  link : (execute powerCode g).mem.readSize .q ((execute powerCode g).regs.get .rsp) = base + 0x78#64
  call : ∃ callee : Crypto.Kzg.FrPow.X86_64.Invocation (powerAnchor base), callee.cpu = execute powerCode g

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem root_value_segment {base : Val} {s g : Cpu} {order : Nat} (c : Invocation base s order)
    (setup : Setup c g) : ∃ t, RootValue c t ∧ PowerSegment c g t := by
  obtain ⟨_, beforeBound, before⟩ := setup.path
  let code := preparePower ++ [nearCall x86PowerDelta x86PowerCall]
  let entry := execute code g
  have entryCanonical : canonical (powerBase base) = true := by
    have h := (c.code .power).code 0 (by decide +kernel)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h.1
  have linkCanonical : canonical (base + 0x78#64) = true := ((c.code .roots).code 0x78 (by decide +kernel)).1
  have effect := call_power_effect setup.pc setup.live entryCanonical
  have eLive : entry.ms = none := by
    dsimp only [entry]
    rw [effect]
    exact setup.live
  have data : DataGrants c.authority code g := by
    dsimp only [code, powerCode]
    rw [data_grants_append]
    have sp : (execute preparePower g).regs.get .rsp = locals s := by
      rw [power_args _ setup.live]
      simpa using setup.stack
    exact ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
      call_data c x86PowerDelta x86PowerCall sp⟩
  have called := fragment_replay fragment_starts.2.1 setup.pc
    (before.keeps_code (c.code .roots) (c.image .roots)) (c.code .roots) data eLive
  have complete := before.append called
  have link : entry.mem.readSize .q (entry.regs.get .rsp) = base + 0x78#64 := by
    dsimp only [entry]
    rw [effect]
    simp [read64_write64]
  have mem : entry.mem = g.mem.writeSize .q (g.regs.get .rsp - 8#64) (base + 0x78#64) := by
    dsimp only [entry]
    rw [effect]
  have args : PowerArgs s entry base order := by
    refine ⟨?_, eLive, ?_, link.symm ▸ linkCanonical, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [entry]; rw [effect]
    · dsimp only [entry]; rw [effect]; simp [setup.stack, childStack]
    · dsimp only [entry]; rw [effect]; simp [setup.stack]
    · dsimp only [entry]; rw [effect]; simp [setup.stack]
    · dsimp only [entry]; rw [effect]; simp [setup.stack]
    · rw [mem, ← setup.stack, point_after_link, setup.stack]
      exact setup.value
    · intro i
      rw [mem, ← setup.stack, word_after_link, setup.stack]
      exact setup.exponentWords i
  obtain ⟨exponentCall, cpuEq, authorityEq⟩ := power_invocation c complete args
  have actual := exponentCall.serial_facts
  have native := of_power exponentCall.serial_trace
  have running := output_live exponentCall
  rw [cpuEq, authorityEq] at native
  rw [cpuEq] at running
  have ret := actual.pc
  have stack := actual.stack
  have outValue := actual.result
  have saved0 := actual.preserved (0 : Fin 6)
  have saved1 := actual.preserved (1 : Fin 6)
  rw [cpuEq] at ret stack outValue saved0 saved1
  refine ⟨_, ⟨⟨_, ?_, complete.append native.widen⟩, ret.trans link, ?_, ?_, ?_, ?_, running, ?_⟩,
    ⟨called.append native.widen, args, link, exponentCall, cpuEq⟩⟩
  · simp only [List.length_append, public_length]
    have child := Crypto.Kzg.FrPow.X86_64.serial_bound exponentCall.cpu
    rw [cpuEq] at child
    have overhead : preparePower.length + [nearCall x86PowerDelta x86PowerCall].length ≤ 10 := by decide
    omega
  · rw [stack, args.stack, childStack, BitVec.sub_add_cancel]
  · apply saved0.trans
    dsimp only [entry]
    rw [effect]
    simpa using setup.table
  · apply saved1.trans
    dsimp only [entry]
    rw [effect]
    simpa using setup.orderReg
  · change (readLimbs _ (entry.regs.get .rdi)).value = _ at outValue
    rw [args.dest] at outValue
    exact outValue.trans (point_answer args)

  · intro p member
    have keeps : (Crypto.Kzg.FrPow.X86_64.serial entry).mem.read p = entry.mem.read p := by
      apply native.keeps_unwritable p
      intro writes
      rcases writes.2 with hit | hit
      · rw [power_stack_slice args.stack] at hit
        exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 0 + 168 ≤ 248; decide)
          (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
      · change (⟨entry.regs.get .rdi, 32⟩ : Region).Contains p at hit
        rw [args.dest, point_slice] at hit
        exact regionSlices_disjoint _ _ _ _ _ c.stackValid (by change 208 + 32 ≤ 248; decide)
          (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
    have linkValid : (⟨childStack s, 8⟩ : Region).Valid := by
      rw [linkage_slice s]
      exact regionSlice_valid _ _ _ c.stackValid (by change 168 + 8 ≤ 296; decide)
    have noLink : ¬(⟨childStack s, 8⟩ : Region).Contains p := by
      rw [linkage_slice s]
      exact fun hit => regionSlices_disjoint _ _ _ _ _ c.stackValid
        (by change 168 + 8 ≤ 248; decide) (by change 248 + 48 ≤ 296; decide) p ⟨hit, member⟩
    have apart : 8 ≤ (p - (g.regs.get .rsp - 8#64)).toNat := by
      rw [setup.stack]
      exact Crypto.ARM64.Imported.caller_outside_delta _ linkValid p noLink
    rw [keeps, mem, Crypto.HMACSHA256.X86_64.store64_outside _ _ _ _ apart]
    exact setup.saves p member

theorem root_value {base : Val} {s g : Cpu} {order : Nat} (c : Invocation base s order)
    (setup : Setup c g) : ∃ t, RootValue c t := by
  obtain ⟨t, facts, _⟩ := root_value_segment c setup
  exact ⟨t, facts⟩

theorem power_paired {base : Val} {s t g h u v : Cpu} {order : Nat}
    {a : Invocation base s order} {b : Invocation base t order}
    (setupA : Setup a g) (setupB : Setup b h) (left : PowerSegment a g u) (right : PowerSegment b h v)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events : List Event, LinkedReplay base a.authority g events u ∧ LinkedReplay base b.authority h events v := by
  obtain ⟨pa, ca⟩ := left.call
  obtain ⟨pb, cb⟩ := right.call
  have localSP : locals s = locals t := congrArg (· - 120#64) stack
  have childSP : childStack s = childStack t := congrArg (· - 8#64) localSP
  have shared : Crypto.Kzg.FrPow.X86_64.SamePublic pa pb := by
    constructor
    · rw [ca, cb, left.args.stack, right.args.stack, childSP]
    · rw [ca, cb, left.args.input, right.args.input, localSP]
    · rw [ca, cb, left.args.expPtr, right.args.expPtr, localSP]
    · rw [ca, cb, point_exponent left.args, point_exponent right.args]
    · rw [ca, cb, left.args.dest, right.args.dest, localSP]
    · rw [ca, cb, left.link, right.link]
  have called := Crypto.Kzg.FrPow.X86_64.trace_public shared
  rw [ca, cb] at called
  have front := power_call_public (setupA.pc.trans setupB.pc.symm)
    (setupA.stack.trans (localSP.trans setupB.stack.symm)) setupA.live setupB.live
  have other := right.path
  rw [← front, ← called] at other
  exact ⟨_, left.path, other⟩

end Crypto.Kzg.RootsOfUnity.X86_64
