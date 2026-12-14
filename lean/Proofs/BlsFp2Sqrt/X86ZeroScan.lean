import Proofs.BlsFp2Sqrt.X86DeltaPath
import Proofs.BlsFp2Sqrt.ARMZeroLoop

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.BlsFp2Inverse.X86_64 (region_access)
open Crypto.BlsFp2Sqrt.ARM64 (zeroFold zero_fold)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)

def zeroOr (off : Nat) : Instr := ⟨.bin .or .q (.reg .rax) (source .rbp (BitVec.ofNat 64 off)), 4⟩

def zeroCode : List Instr :=
  [load .rax .rbp 48#64 4,zeroOr 56,zeroOr 64,zeroOr 72,zeroOr 80,zeroOr 88,squareTest]

def scan (s : Cpu) := execute zeroCode s

theorem zero_checked : CodePacket 206 zeroCode := checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)

private theorem zero_or_step (s : Cpu) (off : Nat) (live : s.ms = none) :
    let w := s.regs.get .rax ||| s.mem.readSize .q (s.regs.get .rbp+BitVec.ofNat 64 off)
    step (zeroOr off) s = {s with
      regs := s.regs.set .rax w
      rip := s.rip+4#64
      flags := Flags.logic .q w s.oracle.draw.1 s.flags, oracle := s.oracle.draw.2} := by
  simp [zeroOr,source,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.locked,
    Cpu.readOperand,Cpu.getReg,Cpu.readMem,Ea.addr,Ea.offset,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Value.writeView_q,Value.trunc_q]

private theorem zero_or_observes (s : Cpu) (off : Nat) :
    wrapperObserves s (zeroOr off) = some [⟨false,s.regs.get .rbp+BitVec.ofNat 64 off,8⟩] := by
  simp [zeroOr,source,wrapperObserves,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset]

def zeroFront (offset : Nat) (ops : List Nat) : List Instr := ops.map (fun delta => zeroOr (offset+delta))

def orTrace (pc ptr : Val) (offset : Nat) : List Nat → List Event
  | [] => []
  | i::rest => (pc,zeroOr (offset + i),[⟨false,ptr+BitVec.ofNat 64 (offset + i),8⟩]) ::
      orTrace (pc+4#64) ptr offset rest

private theorem or_packet {base : Val} (c : Invocation base) {s : Cpu} (offset off : Nat) (ops : List Nat)
    (pc : s.rip = base+BitVec.ofNat 64 off) (live : s.ms = none)
    (budget : off+4 * ops.length ≤ byteLength instructionBytes)
    (read : ∀ j ∈ ops, DataPermitted c.authority ⟨false,s.regs.get .rbp+BitVec.ofNat 64 (offset+j),8⟩) :
    AllowedPacket base c.authority off (zeroFront offset ops) s (orTrace s.rip (s.regs.get .rbp) offset ops)
      (execute (zeroFront offset ops) s) := by
  induction ops generalizing off s with
  | nil => exact ⟨rfl,rfl⟩
  | cons j tail ih =>
    let next := step (zeroOr (offset+j)) s
    have st := zero_or_step s (offset+j) live
    have nextLive : next.ms = none := (congrArg Cpu.ms st).trans live
    have atPC : next.rip = s.rip+4#64 := congrArg Cpu.rip st
    have nextPC : next.rip = base+BitVec.ofNat 64 (off+4) := by
      rw [atPC,pc,BitVec.ofNat_add,BitVec.add_assoc]
    have ptr : next.regs.get .rbp = s.regs.get .rbp := by
      change next = _ at st
      rw [st,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ GPR.rbp)]
    have rhs : off+4+4 * tail.length ≤ byteLength instructionBytes := by
      simp only [List.length_cons,Nat.mul_succ] at budget; omega
    have child := ih (s := next) (off+4) nextPC nextLive rhs (fun i h => by rw [ptr]; exact read i (List.mem_cons_of_mem _ h))
    rw [atPC,ptr] at child
    exact permitted_step c pc live (zero_or_observes s (offset+j))
      (fun a present => (List.mem_singleton.mp present).symm ▸ read j List.mem_cons_self) (by change off+4 ≤ byteLength instructionBytes; omega) child

structure ZeroScanned (s t : Cpu) : Prop where
  pc : t.rip = s.rip+27#64
  memory : t.mem = s.mem
  live : t.ms = none
  saved : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  zero : t.flags.zf = true ↔ (readLimbs s.mem (s.regs.get .rbp+48#64)).value = 0

set_option maxRecDepth 18000 in
theorem scan_effect (s : Cpu) (live : s.ms = none) : ZeroScanned s (scan s) := by
  have raw : (byteView s.mem).read64 (s.regs.get .rbp+48#64) |||
    (byteView s.mem).read64 (s.regs.get .rbp+56#64) |||
    (byteView s.mem).read64 (s.regs.get .rbp+64#64) |||
    (byteView s.mem).read64 (s.regs.get .rbp+72#64) |||
    (byteView s.mem).read64 (s.regs.get .rbp+80#64) |||
    (byteView s.mem).read64 (s.regs.get .rbp+88#64) =
      zeroFold (byteView s.mem) 6 (s.regs.get .rbp+48#64) 0#64 := by
    simp [zeroFold,BitVec.add_assoc]
  have isZero : zeroFold (byteView s.mem) 6 (s.regs.get .rbp+48#64) 0#64 = 0#64 ↔
      (readLimbs s.mem (s.regs.get .rbp+48#64)).value = 0 := by
    change _ ↔ (Crypto.BlsFpNeg.X86_64.memoryWords s (s.regs.get .rbp+48#64)).value = 0
    rw [Crypto.BlsFp2Square.X86_64.words_view]
    exact zero_fold _ _
  unfold scan
  simp only [zeroCode,execute,List.foldl_cons,List.foldl_nil]
  rw [read_step _ _ _ _ _ live]
  rw [zero_or_step _ 56 (by exact live)]
  rw [zero_or_step _ 64 (by exact live)]
  rw [zero_or_step _ 72 (by exact live)]
  rw [zero_or_step _ 80 (by exact live)]
  rw [zero_or_step _ 88 (by exact live)]
  rw [square_test _ (by exact live)]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,live]
  · intro r untouched
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm untouched)]
  · simp only [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,beq_iff_eq,byteView_read64]
    exact raw ▸ isZero

def scanTrace (pc ptr : Val) : List Event :=
  [(pc,load .rax .rbp 48#64 4,[⟨false,ptr+48#64,8⟩])] ++
    orTrace (pc+4#64) ptr 0 [56,64,72,80,88] ++ [(pc+24#64,squareTest,[])]

set_option maxRecDepth 18000 in
theorem scan_linked {base : Val} {c : Invocation base} {s : Cpu} (r : Midpoint c s) :
    LinkedReplay (family base) c.authority s (scanTrace s.rip (s.regs.get .rbp)) (scan s) := by
  let first := load .rax .rbp 48#64 4
  let middle := zeroFront 0 [56,64,72,80,88]
  let a := step first s
  let b := execute middle a
  have effect := read_step s .rax .rbp 48#64 4 r.live
  have liveA : a.ms = none := (congrArg Cpu.ms effect).trans r.live
  have ptr : a.regs.get .rbp = s.regs.get .rbp := by
    change a = _ at effect
    rw [effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbp)]
  have field (off : Nat) (fits : off+8 ≤ 96) : DataPermitted c.authority ⟨false,s.regs.get .rbp+BitVec.ofNat 64 off,8⟩ := by
    rw [r.pointers.input]
    exact region_access _ c.input.extent false c.input.read _ _ fits
  have pcA : a.rip = s.rip+4#64 := congrArg Cpu.rip effect
  have atA : a.rip = base+210#64 := by rw [pcA,r.pc,BitVec.add_assoc]; rfl
  have initial := permitted_step c (off := 206) r.pc r.live (load_observes s .rax .rbp 48#64 4)
    (fun _ h => (List.mem_singleton.mp h).symm ▸ field 48 (by decide))
    (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (show AllowedPacket base c.authority 210 [] a [] a from ⟨rfl,rfl⟩)
  have inner := or_packet c (s := a) 0 210 [56,64,72,80,88] atA liveA (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)
    (fun i h => by
      rw [ptr]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> exact field _ (by decide))
  have group := append_allowed initial inner
  have ends (off : Nat) (l : List Nat) (t : Cpu) (alive : t.ms = none) :
      (execute (zeroFront off l) t).rip = t.rip+BitVec.ofNat 64 (4 * l.length) ∧
      (execute (zeroFront off l) t).ms = none := by
    induction l generalizing t with
    | nil => exact ⟨(BitVec.add_zero _).symm, alive⟩
    | cons i rest ih =>
      let next := step (zeroOr (off + i)) t
      have eq := zero_or_step t (off + i) alive
      have pc : next.rip = t.rip+4#64 := congrArg Cpu.rip eq
      have active : next.ms = none := (congrArg Cpu.ms eq).trans alive
      obtain ⟨later,still⟩ := ih next active
      refine ⟨later.trans ?_,still⟩
      rw [pc,BitVec.add_assoc,List.length_cons,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_comm 4#64]
  have facts := ends 0 [56,64,72,80,88] a liveA
  have pcB : b.rip = s.rip+24#64 := by
    have linear : b.rip = a.rip+20#64 := facts.1
    rw [linear,pcA,BitVec.add_assoc]
    rfl
  have loc : b.rip = base+230#64 := by rw [pcB,r.pc,BitVec.add_assoc]; rfl
  have last := permitted_step c (off := 230) loc facts.2 (i := squareTest) (data := []) rfl (by simp)
    (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (show AllowedPacket base c.authority 233 [] (step squareTest b) [] (step squareTest b) from ⟨rfl,rfl⟩)
  have entire := append_allowed group last
  rw [pcA,ptr,pcB] at entire
  exact wrapper_run c zero_checked (loaded_wrapper_view (r.context.loaded .wrapper)) entire

end Crypto.BlsFp2Sqrt.X86_64
