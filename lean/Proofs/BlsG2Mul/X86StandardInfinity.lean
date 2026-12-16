import Proofs.BlsG2Mul.X86StandardZeroReplay
import Proofs.BlsG2Mul.X86StandardOneWords

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6200000

namespace Crypto.BlsG2Mul.Standard.X86_64.InitSite
open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register ReadWord WriteWord)
open Crypto.BlsG2Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsG2Add (wordAt)

def target (k : InitSite) (s : Cpu) := s.regs.get .rsp+k.dst
def next : InitSite → Nat | .start => 326 | .round => 654 | .finish => 1065

structure Ready (k : InitSite) (base : Val) (a : Authority) (s : Cpu) : Prop where
  entry : Site base a s (BitVec.ofNat 64 (k.pos false))
  valid : (pointRegion (k.target s)).Valid
  pool : (⟨oneLiteral base,48⟩ : Region).Valid
  apart : (pointRegion (k.target s)).Disjoint ⟨oneLiteral base,48⟩
  reads : ∀ i : Fin 6, ReadWord a (oneLiteral base+BitVec.ofNat 64 (8 * (i.val : Nat)))
  writes : ∀ i : Fin 36, WriteWord a (k.target s + BitVec.ofNat 64 (8 * (i.val : Nat)))

variable {k : InitSite} {base : Val} {a : Authority} {s : Cpu}

private theorem Ready.part (r : k.Ready base a s) (off : Nat) (bound : off+144 ≤ 288) :
    (BlsG1Double.pointRegion (k.target s+BitVec.ofNat 64 off)).Valid ∧
    (BlsG1Double.pointRegion (k.target s+BitVec.ofNat 64 off)).Disjoint ⟨oneLiteral base,48⟩ :=
  ⟨slice_valid _ off 144 r.valid bound (by decide),fun p hit => r.apart p
    ⟨slice_inside _ off 144 r.valid bound (by decide) p hit.1,hit.2⟩⟩

private theorem Ready.write (r : k.Ready base a s) (off n : Nat) (bound : off+n ≤ 36)
    (i : Fin n) : WriteWord a (k.target s+BitVec.ofNat 64 (8*off)+BitVec.ofNat 64 (8 * (i.val : Nat))) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]
  exact r.writes ⟨off + i.val,by omega⟩

def Held (s t : Cpu) := ∀ r : GPR, r ≠ .rcx → r ≠ .rdx → r ≠ .rax → t.regs.get r = s.regs.get r

private theorem setup_held (k : InitSite) (second : Bool) (s : Cpu) (live : s.ms = none) :
    Held s (execute (k.oneSetup second) s) ∧ Held s (execute (k.zeroSetup second) s) := by
  constructor
  · intro r hc hd ha
    simp (config := {decide := true}) [oneSetup,zeroSetup,execute,lea_reg,step,Op.lockIllegal,Operand.locked,
      Cpu.stopped,live,Cpu.setReg,Cpu.setRip,Ea.addr,Ea.offset,Value.writeView_q,Regs.get_set_ne,
      Regs.get_set_same,fromReg,Scale.toVal,clearEax,clear_register,Ne.symm hc,Ne.symm hd,Ne.symm ha]
  · intro r hc hd ha
    simp (config := {decide := true}) [zeroSetup,execute,lea_reg,clearEax,clear_register,
      Regs.get_set_ne,Regs.get_set_same,live,Ne.symm hc,Ne.symm ha]

def realX (k : InitSite) (s : Cpu) := execute (k.onePhase false) s
def initX (k : InitSite) (s : Cpu) := execute (k.zeroPrep false) (k.realX s)
def realY (k : InitSite) (s : Cpu) := execute (k.onePhase true) (k.initX s)
def done (k : InitSite) (s : Cpu) := execute (k.zeroPrep true) (k.realY s)
def events (k : InitSite) (s : Cpu) :=
  ((parentTrace (k.onePhase false) s ++ parentTrace (k.zeroPrep false) (k.realX s)) ++
    parentTrace (k.onePhase true) (k.initX s)) ++ parentTrace (k.zeroPrep true) (k.realY s)

theorem replay (r : k.Ready base a s) :
    LinkedReplay (family base) a s (k.events s) (k.done s) ∧
    Site base a (k.done s) (BitVec.ofNat 64 k.next) ∧ Held s (k.done s) ∧
    byteView (k.done s).mem = initialized (byteView s.mem) (k.target s) (oneLiteral base) := by
  let b := k.realX s
  let c := k.initX s
  let e := k.realY s
  let f := k.done s
  have entry0 := r.entry
  have sp0 : s.regs.get .rsp = s.regs.get .rsp := rfl
  have addr0 : s.regs.get .rsp + k.slot false =
      k.target s+BitVec.ofNat 64 (8*0) := by
    unfold target slot
    rw [BitVec.add_assoc]
    rfl
  have seg0 := r.part 0 (by decide)
  have setup0 := one_setup base s k false entry0.live entry0.pc
  obtain ⟨p0,h0⟩ := one_phase_replay s k false entry0.live entry0.pc entry0.code
    entry0.access r.pool (by rw [addr0]; exact seg0.1) (by rw [addr0]; exact seg0.2) r.reads
    (by rw [addr0]; exact r.write 0 6 (by decide))
  have m0 := copy_memory entry0.live entry0.pc h0
  rw [addr0] at m0
  rw [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero] at m0
  have held0 : Held s b := fun j hc hd ha =>
    (h0.stable j ha).trans ((setup_held k false s entry0.live).1 j hc hd ha)
  have sp1 : b.regs.get .rsp = s.regs.get .rsp :=
    (held0 .rsp (by decide) (by decide) (by decide)).trans sp0
  have entry1 : Site base a b (BitVec.ofNat 64 (k.zpos false)) := by
    refine ⟨?_,h0.live,p0.keeps_code ⟨entry0.access.code,entry0.access.separate⟩ entry0.code,entry0.access⟩
    rw [show b.rip = _ from h0.pc,setup0.2.2.2.1,entry0.pc]
    simp only [BitVec.add_assoc]
    cases k <;> rfl
  have addr1 : b.regs.get .rsp + k.zslot false =
      k.target s+BitVec.ofNat 64 (8*6) := by
    rw [sp1]
    unfold target zslot
    rw [BitVec.add_assoc]
    rfl
  have setup1 := k.zero_setup false b entry1.live
  obtain ⟨p1,h1⟩ := zero_replay b k false entry1 (by
    rw [addr1]; exact r.write 6 (zcount false) (by decide))
  have m1 : byteView c.mem =
      writeWords (byteView b.mem) (k.target s+48#64) (fun _ => 0) 6 := by
    rw [show byteView c.mem = _ from h1.memory,setup1.2.2.2.2.1,addr1]
    rfl
  have held1 : Held b c := fun j hc hd ha =>
    (h1.stable j hc).trans ((setup_held k false b entry1.live).2 j hc hd ha)
  have sp2 : c.regs.get .rsp = s.regs.get .rsp :=
    (held1 .rsp (by decide) (by decide) (by decide)).trans sp1
  have entry2 : Site base a c (BitVec.ofNat 64 (k.pos true)) := by
    refine ⟨?_,h1.live,p1.keeps_code ⟨entry1.access.code,entry1.access.separate⟩ entry1.code,entry1.access⟩
    rw [show c.rip = _ from h1.pc,setup1.2.2.2.1,entry1.pc]
    simp only [BitVec.add_assoc]
    cases k <;> rfl
  have addr2 : c.regs.get .rsp + k.slot true =
      k.target s+BitVec.ofNat 64 (8*12) := by
    rw [sp2]
    unfold target slot
    rw [BitVec.add_assoc]
    rfl
  have seg2 := r.part 96 (by decide)
  have setup2 := one_setup base c k true entry2.live entry2.pc
  obtain ⟨p2,h2⟩ := one_phase_replay c k true entry2.live entry2.pc entry2.code
    entry2.access r.pool (by rw [addr2]; exact seg2.1) (by rw [addr2]; exact seg2.2) r.reads
    (by rw [addr2]; exact r.write 12 6 (by decide))
  have m2 := copy_memory entry2.live entry2.pc h2
  rw [addr2] at m2
  have held2 : Held c e := fun j hc hd ha =>
    (h2.stable j ha).trans ((setup_held k true c entry2.live).1 j hc hd ha)
  have sp3 : e.regs.get .rsp = s.regs.get .rsp :=
    (held2 .rsp (by decide) (by decide) (by decide)).trans sp2
  have entry3 : Site base a e (BitVec.ofNat 64 (k.zpos true)) := by
    refine ⟨?_,h2.live,p2.keeps_code ⟨entry2.access.code,entry2.access.separate⟩ entry2.code,entry2.access⟩
    rw [show e.rip = _ from h2.pc,setup2.2.2.2.1,entry2.pc]
    simp only [BitVec.add_assoc]
    cases k <;> rfl
  have addr3 : e.regs.get .rsp + k.zslot true =
      k.target s+BitVec.ofNat 64 (8*18) := by
    rw [sp3]
    unfold target zslot
    rw [BitVec.add_assoc]
    rfl
  have setup3 := k.zero_setup true e entry3.live
  obtain ⟨p3,h3⟩ := zero_replay e k true entry3 (by
    rw [addr3]; exact r.write 18 (zcount true) (by decide))
  have m3 : byteView f.mem =
      writeWords (byteView e.mem) (k.target s+144#64) (fun _ => 0) 18 := by
    rw [show byteView f.mem = _ from h3.memory,setup3.2.2.2.2.1,addr3]
    rfl
  have held3 : Held e f := fun j hc hd ha =>
    (h3.stable j hc).trans ((setup_held k true e entry3.live).2 j hc hd ha)
  have sp4 : f.regs.get .rsp = s.regs.get .rsp :=
    (held3 .rsp (by decide) (by decide) (by decide)).trans sp3
  have entry4 : Site base a f (BitVec.ofNat 64 k.next) := by
    refine ⟨?_,h3.live,p3.keeps_code ⟨entry3.access.code,entry3.access.separate⟩ entry3.code,entry3.access⟩
    rw [show f.rip = _ from h3.pc,setup3.2.2.2.1,entry3.pc]
    simp only [BitVec.add_assoc]
    cases k <;> rfl
  refine ⟨((p0.append p1).append p2).append p3,entry4,?_,?_⟩
  · intro j hc hd ha
    exact (held3 j hc hd ha).trans ((held2 j hc hd ha).trans ((held1 j hc hd ha).trans (held0 j hc hd ha)))
  · exact init_memory r.valid r.pool r.apart m0 m1 m2 m3

#print axioms replay
end Crypto.BlsG2Mul.Standard.X86_64.InitSite
