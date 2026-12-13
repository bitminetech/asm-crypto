import Proofs.X86_64.SHAObserved
import Proofs.X86_64.MemoryEffect

namespace Crypto.X86_64.SHA

open X86
open Crypto.ARM64.Imported (DataAccess)

def MemoryAgrees (P : Val → Prop) (m n : Mem) : Prop := ∀ p, P p → m.read p = n.read p

private theorem write_agrees (P : Val → Prop) {m n : Mem} (same : MemoryAgrees P m n)
    (w : Nat) (a value : Val) :
    MemoryAgrees P (m.writeN a value w) (n.writeN a value w) := by
  induction w generalizing a value m n with
  | zero => exact same
  | succ w ih =>
    apply ih
    intro p hp
    by_cases eq : p = a
    · subst p
      simp
    · rw [Mem.read_write_ne _ _ _ _ eq, Mem.read_write_ne _ _ _ _ eq]
      exact same p hp

private theorem scalar_writes_agree (P : Val → Prop) {m n : Mem} (same : MemoryAgrees P m n)
    (effect : MemoryEffect) :
    MemoryAgrees P (effect.apply m) (effect.apply n) := by
  cases effect with
  | none => exact same
  | write size address value => exact write_agrees P same size.bytes address value

private theorem loaded128 (P : Val → Prop) (s : Cpu) (m : Mem) (a : Val)
    (same : MemoryAgrees P s.mem m) (bytes : ∀ j < 16, P (a + BitVec.ofNat 64 j)) :
    ({s with mem := m} : Cpu).readMem128 a = s.readMem128 a := by
  have read (off : Nat) (small : off + 8 ≤ 16) :
      m.readSize .q (a + BitVec.ofNat 64 off) = s.mem.readSize .q (a + BitVec.ofNat 64 off) := by
    apply Mem.readN_congr
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (same _ (bytes _ (by change j < 8 at hj; omega))).symm
  have low := read 0 (by decide)
  have high := read 8 (by decide)
  simp only [BitVec.add_zero] at low
  change m.readSize .q (a + 8) = s.mem.readSize .q (a + 8) at high
  simp only [Cpu.readMem128, Cpu.readMem, low, high]

private theorem projected_halt (s : Cpu) (m : Mem) (err : MsErr) :
    (({s with mem := m} : Cpu).halt err) = {s.halt err with mem := m} := by
  cases h : s.ms <;> simp [Cpu.halt, h]

theorem scalar_step_memory_locality (P : Val → Prop) (i : Instr) (s : Cpu) (m : Mem)
    (same : MemoryAgrees P s.mem m) (scalar : ScalarLeaf i)
    (observed : Crypto.X86_64.dataAccesses i s = some accesses)
    (inScope : ∀ p, ObservedByte accesses false p → P p) :
    let serial := X86.step i s
    let resumed := X86.step i {s with mem := m}
    resumed = {serial with mem := resumed.mem} ∧ MemoryAgrees P serial.mem resumed.mem := by
  obtain ⟨effect,_,original,resumed⟩ :=
    scalar_memory_effect i s m accesses scalar observed (fun p hit => (same p (inScope p hit)).symm)
  simpa only [resumed, original] using
    (show ({X86.step i s with mem := effect.apply m} : Cpu) =
        {X86.step i s with mem := effect.apply m} ∧
      MemoryAgrees P (effect.apply s.mem) (effect.apply m) from ⟨rfl,scalar_writes_agree P same effect⟩)

theorem vector_load_memory_locality (P : Val → Prop) (s : Cpu) (m : Mem)
    (k : VMovKind) (d : XmmReg) (ea : Ea) (len : Nat)
    (same : MemoryAgrees P s.mem m) (live : s.stopped = false) (unlocked : ea.lock = false)
    (bytes : ∀ j < 16, P (ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 j)) :
    let i : Instr := ⟨.vload k d ea, len⟩
    let serial := X86.step i s
    let resumed := X86.step i {s with mem := m}
    resumed = {serial with mem := resumed.mem} ∧ MemoryAgrees P serial.mem resumed.mem := by
  have live' : ({s with mem := m} : Cpu).stopped = false := live
  have addr : ea.addr {s with mem := m} (s.rip + BitVec.ofNat 64 len) =
      ea.addr s (s.rip + BitVec.ofNat 64 len) := by
    rw [Ea.addr_eq_segBase_add, Ea.addr_eq_segBase_add]
    cases ea.seg with
    | none => rfl
    | some seg => cases seg <;> rfl
  simp only [X86.step, live, live', Bool.false_eq_true, if_false, Op.lockIllegal, Op.anyLocked, unlocked, Bool.false_and, addr, loaded128 P s m _ same bytes]
  by_cases fault : (k.aligned && !aligned16 (ea.addr s (s.rip + BitVec.ofNat 64 len))) = true
  · simp only [fault, if_true, projected_halt]
    have unchanged : (s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")).mem = s.mem := by cases h : s.ms <;> simp [Cpu.halt, h]
    exact ⟨True.intro, by simpa only [unchanged] using same⟩
  · simp only [fault, Bool.false_eq_true, if_false]
    exact ⟨rfl,same⟩

theorem vector_store_memory_locality (P : Val → Prop) (s : Cpu) (m : Mem)
    (k : VMovKind) (ea : Ea) (src : XmmReg) (len : Nat)
    (same : MemoryAgrees P s.mem m) (live : s.stopped = false) (unlocked : ea.lock = false) :
    let i : Instr := ⟨.vstore k ea src, len⟩
    let serial := X86.step i s
    let resumed := X86.step i {s with mem := m}
    resumed = {serial with mem := resumed.mem} ∧ MemoryAgrees P serial.mem resumed.mem := by
  have live' : ({s with mem := m} : Cpu).stopped = false := live
  have addr : ea.addr {s with mem := m} (s.rip + BitVec.ofNat 64 len) =
      ea.addr s (s.rip + BitVec.ofNat 64 len) := by
    rw [Ea.addr_eq_segBase_add, Ea.addr_eq_segBase_add]
    cases ea.seg with
    | none => rfl
    | some seg => cases seg <;> rfl
  simp only [X86.step, live, live', Bool.false_eq_true, if_false, Op.lockIllegal, Op.anyLocked,
    unlocked, Bool.false_and, addr]
  by_cases fault : (k.aligned && !aligned16 (ea.addr s (s.rip + BitVec.ofNat 64 len))) = true
  · simp only [fault, if_true, projected_halt]
    have unchanged : (s.halt (.byDesign "an aligned 128-bit move at an address that is not 16-byte aligned (#GP(0))")).mem = s.mem := by
      cases h : s.ms <;> simp [Cpu.halt, h]
    exact ⟨True.intro, by simpa only [unchanged] using same⟩
  · simp only [fault, Bool.false_eq_true, if_false]
    exact ⟨rfl, write_agrees P (write_agrees P same 8 _ _) 8 _ _⟩

private inductive RegisterVector : Op → Type where
  | mov : ∀ k d s, RegisterVector (.vmov k d s)
  | shuf : ∀ k d s imm, RegisterVector (.vshuf k d s imm)
  | shufb : ∀ d s, RegisterVector (.vshufb d s)
  | alignr : ∀ d s imm, RegisterVector (.valignr d s imm)
  | sha : ∀ k d s, RegisterVector (.vsha k d s)
  | addd : ∀ d s, RegisterVector (.vbin .addd d s)
  | xor : ∀ d s, RegisterVector (.vbin .xor d s)
  | unpckhq : ∀ d s, RegisterVector (.vbin .unpckhq d s)
  | unpcklq : ∀ d s, RegisterVector (.vbin .unpcklq d s)

private inductive LocalOp : Op → Type where
  | scalar (form : ScalarForm) : LocalOp form.op
  | vector (form : RegisterVector op) : LocalOp op
  | load (k : VMovKind) (d : XmmReg) (a : Ea) (unlocked : a.lock = false) : LocalOp (.vload k d a)
  | store (k : VMovKind) (a : Ea) (s : XmmReg) (unlocked : a.lock = false) : LocalOp (.vstore k a s)

private def localOp : (op : Op) → Option (LocalOp op)
  | .mov sz d s => some (.scalar (.mov sz d s))
  | .movx .zero sz .b d s => some (.scalar (.zeroExtendByte sz d s))
  | .lea sz d s => some (.scalar (.lea sz d s))
  | .push .q (.reg r) => some (.scalar (.push r))
  | .pop .q (.reg r) => some (.scalar (.pop r))
  | .bin k sz d s => some (.scalar (.bin k sz d s))
  | .un .inc sz d => some (.scalar (.count true sz d))
  | .un .dec sz d => some (.scalar (.count false sz d))
  | .rot .ror sz d (.imm8 n) => some (.scalar (.ror sz d n))
  | .shift .shl sz d (.imm8 n) => some (.scalar (.shl sz d n))
  | .shift .shr sz d (.imm8 n) => some (.scalar (.shr sz d n))
  | .bswap sz d => some (.scalar (.bswap sz d))
  | .jmp (.rel d) => some (.scalar (.jump d))
  | .jcc c d => some (.scalar (.branch c d))
  | .ret => some (.scalar .ret)
  | .vload k d a => if h : a.lock = false then some (.load k d a h) else none
  | .vstore k a s => if h : a.lock = false then some (.store k a s h) else none
  | .vmov k d s => some (.vector (.mov k d s))
  | .vshuf k d s imm => some (.vector (.shuf k d s imm))
  | .vshufb d s => some (.vector (.shufb d s))
  | .valignr d s imm => some (.vector (.alignr d s imm))
  | .vsha k d s => some (.vector (.sha k d s))
  | .vbin .addd d s => some (.vector (.addd d s))
  | .vbin .xor d s => some (.vector (.xor d s))
  | .vbin .unpckhq d s => some (.vector (.unpckhq d s))
  | .vbin .unpcklq d s => some (.vector (.unpcklq d s))
  | _ => none

def localForm (i : Instr) : Bool := (localOp i.op).isSome

private theorem accessTrace_scalar (f : ScalarForm) (len : Nat) (s : Cpu) :
    accessTrace ⟨f.op,len⟩ s = Crypto.X86_64.dataAccesses ⟨f.op,len⟩ s := by
  cases f <;> rfl

theorem step_memory_locality (P : Val → Prop) (i : Instr) (s : Cpu) (m : Mem)
    (same : MemoryAgrees P s.mem m) (form : localForm i = true) (live : s.stopped = false)
    (observed : accessTrace i s = some accesses)
    (inScope : ∀ p, ObservedByte accesses false p → P p) :
    let serial := X86.step i s
    let resumed := X86.step i {s with mem := m}
    resumed = {serial with mem := resumed.mem} ∧ MemoryAgrees P serial.mem resumed.mem := by
  rcases i with ⟨op,len⟩
  change (localOp op).isSome = true at form
  cases h : localOp op with
  | none => simp [h] at form
  | some allowed =>
    cases allowed with
    | scalar f =>
      rw [accessTrace_scalar] at observed
      exact scalar_step_memory_locality P _ s m same ⟨f,rfl⟩ observed inScope
    | load k d a unlocked =>
      change some [⟨false, a.addr s (s.rip + BitVec.ofNat 64 len),16⟩] = some accesses at observed
      injection observed with equal
      subst accesses
      exact vector_load_memory_locality P s m k d a len same live unlocked
        (fun j hj => inScope _ ⟨_, List.mem_singleton_self _, rfl, j, hj, rfl⟩)
    | store k a src unlocked => exact vector_store_memory_locality P s m k a src len same live unlocked
    | vector v =>
      have live' : ({s with mem := m} : Cpu).stopped = false := live
      cases v <;> simp only [X86.step, live, live', Op.lockIllegal, Op.anyLocked, Bool.false_and,
        Bool.false_eq_true, if_false, vbinFlags, Cpu.withSimd_zero,
        show VBinKind.addd.isMinMax = false from rfl, show VBinKind.xor.isMinMax = false from rfl,
        show VBinKind.unpckhq.isMinMax = false from rfl, show VBinKind.unpcklq.isMinMax = false from rfl]
      all_goals exact ⟨rfl,same⟩

private theorem effective_address (s : Cpu) (m : Mem) (ea : Ea) (nr : Val) :
    ea.addr {s with mem := m} nr = ea.addr s nr := by
  rw [Ea.addr_eq_segBase_add, Ea.addr_eq_segBase_add]
  cases ea.seg with
  | none => rfl
  | some seg => cases seg <;> rfl

private theorem operand_same (s : Cpu) (m : Mem) (nr : Val) (w : Bool) (sz : Size) (o : Operand) :
    operandAccess {s with mem := m} nr w sz o = operandAccess s nr w sz o := by
  cases o <;> simp only [operandAccess, effective_address]

theorem accessTrace_replace_memory (i : Instr) (s : Cpu) (m : Mem) :
    accessTrace i {s with mem := m} = accessTrace i s := by
  rcases i with ⟨op,len⟩
  cases op <;> simp only [accessTrace, Crypto.X86_64.dataAccesses, effective_address, operand_same]
  all_goals rfl

private theorem blocks_local (n : Nat) : (blockLoopCode n).all localForm = true := by
  have check : (blockLoopCode 1).all localForm = true := by decide +kernel
  simp only [blockLoopCode, List.all_append, Bool.and_eq_true] at check
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [blockLoopCode, List.all_append, Bool.and_eq_true, ih, and_true]
    exact check.1

private theorem copy_local (n : Nat) : (copyPrefixCode n).all localForm = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPrefixCode, List.replicate_succ, List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨by decide +kernel, ih⟩

private theorem suffix_local (n : Nat) : (suffixCode n).all localForm = true := by
  rw [suffixCode_cases]
  split <;> decide +kernel

theorem native_tape_local (data : ByteArray) : (nativeCallCode data).all localForm = true := by
  simp only [nativeCallCode, preparedCallCode, paddingCode, preparedLoopsCode, List.all_append, Bool.and_eq_true,
    blocks_local, copy_local, suffix_local, true_and]
  all_goals decide +kernel

end Crypto.X86_64.SHA
