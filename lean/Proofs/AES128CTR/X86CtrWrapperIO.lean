import Proofs.AES128CTR.X86CtrWrapperExpand

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key)
open Crypto.ChaCha20 (atByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside)
open Crypto.ARM64.Imported (region_store_delta address_delta)

def wrapperHeader (s : Cpu) : Cpu := execute wrapperHeaderCode (wrapperExpanded s)
def wrapperReady (s : Cpu) : Cpu := wrapperXorEntry (wrapperHeader s)
def wrapperSource (s : Cpu) : Val := s.regs.get .rdx + s.mem.readSize .q (s.regs.get .rdx + 8#64)
def wrapperTarget (s : Cpu) : Val := s.regs.get .rcx + 24#64
def wrapperHeaderBase (s : Cpu) : Val := s.regs.get .rcx + 8#64

structure OutsideWrapperIO (s : Cpu) (p : Val) : Prop where
  table : 704 ≤ (p - wrapperStack s).toNat
  work : 664 ≤ (p - (wrapperStack s - 664#64)).toNat
  header : 16 ≤ (p - wrapperHeaderBase s).toNat

structure WrapperIOAccess (base : Val) (s : Cpu) : Prop where
  expand : WrapperExpandAccess base s
  helper : canonical (ctrXorPC base 0) = true
  offset : ∀ j : Fin 8, let p := s.regs.get .rdx + 8#64 + BitVec.ofNat 64 j.val
    OutsideWrapperIO s p ∧ 48 ≤ (p - savedBase s).toNat
  tableOutsideHeader : ∀ (r : Fin 11) (i j : Fin 8),
    16 ≤ (laneAddress (wrapperScheduleSlot s r) i + BitVec.ofNat 64 j.val - wrapperHeaderBase s).toNat

structure WrapperReadyEffect (base : Val) (s expanded out : Cpu) (key : AES128Key) : Prop where
  schedulePtr : out.regs.get .rdi = wrapperStack s
  counter : out.regs.get .rsi = s.regs.get .rsi
  source : out.regs.get .rdx = wrapperSource s
  target : out.regs.get .rcx = wrapperTarget s
  length : out.regs.get .r8 = wrapperInputCount s
  mode : out.regs.get .r9 = 0#64
  stack : out.regs.get .rsp = wrapperStack s - 8#64
  link : out.mem.readSize .q (out.regs.get .rsp) = wrapperPC base 0x6a
  values : ∀ i : Fin 11, encryptReadPlanes out (wrapperScheduleSlot s i) = schedulePlanes key i
  outputHeader : out.mem =
    ((expanded.mem.writeSize .q (wrapperHeaderBase s) 24#64).writeSize .q (s.regs.get .rcx + 16#64)
      (wrapperInputCount s)).writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x6a)
  frame : ∀ p, OutsideWrapperIO s p → out.mem.read p = (pushedMemory s 6).read p
  live : out.ms = none
  pc : out.rip = ctrXorPC base 0

abbrev WrapperReadyResult (base : Val) (s out : Cpu) (key : AES128Key) : Prop :=
  WrapperReadyEffect base s (wrapperExpanded s) out key

private theorem header_outside (s : Cpu) (m : Mem) (p : Val) (away : 16 ≤ (p - wrapperHeaderBase s).toNat) :
    ((m.writeSize .q (wrapperHeaderBase s) 24#64).writeSize .q (s.regs.get .rcx + 16#64) (wrapperInputCount s)).read p = m.read p := by
  have offset : s.regs.get .rcx + 16#64 = wrapperHeaderBase s + BitVec.ofNat 64 8 := by
    unfold wrapperHeaderBase
    rw [BitVec.add_assoc]
    rfl
  have count : 8 ≤ (p - (s.regs.get .rcx + 16#64)).toNat := by
    rw [offset]
    exact region_store_delta _ _ _ _ _ (by decide) away
  exact (store64_outside _ _ _ _ count).trans (store64_outside _ _ _ _ (Nat.le_trans (by decide) away))

theorem wrapper_call_slot (s : Cpu) (p : Val) (away : 664 ≤ (p - (wrapperStack s - 664#64)).toNat) :
    8 ≤ (p - (wrapperStack s - 8#64)).toNat := by
  have address : wrapperStack s - 8#64 = (wrapperStack s - 664#64) + BitVec.ofNat 64 656 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [address]
  exact region_store_delta _ _ _ _ _ (by decide) away

private theorem key_outside_call (s : Cpu) (r : Fin 11) (i j : Fin 8) :
    8 ≤ (laneAddress (wrapperScheduleSlot s r) i + BitVec.ofNat 64 j.val - (wrapperStack s - 8#64)).toNat := by
  have a := r.isLt
  have b := i.isLt
  have c := j.isLt
  unfold laneAddress wrapperScheduleSlot
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    BitVec.sub_eq_add_neg (wrapperStack s) 8#64, Crypto.ARM64.Imported.bv_add_sub_add_left,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

attribute [local irreducible] wrapperExpanded execute wrapperXorEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
private theorem wrapper_ready_compose (base : Val) (s cipher header args out : Cpu) (key : AES128Key)
    (access : WrapperIOAccess base s) (expanded : WrapperExpandedResult base s cipher key)
    (formula : header = {cipher with mem := wrapperOutputHeader cipher, rip := cipher.rip + 12#64})
    (argRegs : args.regs = ((((((header.regs.set .rdi (header.regs.get .rsp)).set .rsi (header.regs.get .rbp)).set
      .rdx (header.mem.readSize .q (header.regs.get .r12 + 8#64) + header.regs.get .r12)).set
      .rcx (header.regs.get .r13 + 24#64)).set .r8 (header.regs.get .r14)).set .r9 0#64))
    (argMem : args.mem = header.mem) (setup : EncryptCallEffect args out (wrapperPC base 0x6a) (ctrXorPC base 0))
    (preserve : ∀ r, r ≠ .rsp → out.regs.get r = args.regs.get r) : WrapperReadyEffect base s cipher out key := by
  let words := ((cipher.mem.writeSize .q (wrapperHeaderBase s) 24#64).writeSize .q (s.regs.get .rcx + 16#64) (wrapperInputCount s))
  have written : header.mem = words := by
    rw [formula, wrapperOutputHeader, expanded.target, expanded.count]
    rfl
  have mirrors (r : GPR) : header.regs.get r = cipher.regs.get r := by
    have same := congrArg (fun t : Cpu => t.regs.get r) formula
    exact same
  have offset : header.mem.readSize .q (header.regs.get .r12 + 8#64) = s.mem.readSize .q (s.regs.get .rdx + 8#64) := by
    rw [mirrors .r12, expanded.input, written]
    apply Mem.readN_congr _ _ _ 8
    intro j hi
    obtain ⟨outside, slots⟩ := access.offset ⟨j,hi⟩
    exact (header_outside _ _ _ outside.header).trans ((expanded.frame _ outside.table outside.work).trans (encrypt4_pushes_outside s _ slots))
  have old (r : GPR) (a : r ≠ .rdi) (b : r ≠ .rsi) (c : r ≠ .rdx) (d : r ≠ .rcx) (e : r ≠ .r8) (f : r ≠ .r9) :
      args.regs.get r = header.regs.get r := by
    rw [show args.regs = _ from argRegs, Regs.get_set_ne _ _ _ _ f.symm, Regs.get_set_ne _ _ _ _ e.symm,
      Regs.get_set_ne _ _ _ _ d.symm, Regs.get_set_ne _ _ _ _ c.symm, Regs.get_set_ne _ _ _ _ b.symm, Regs.get_set_ne _ _ _ _ a.symm]
  have stack : args.regs.get .rsp = wrapperStack s :=
    (old _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ((mirrors _).trans expanded.stack)
  have memory : out.mem = words.writeSize .q (wrapperStack s - 8#64) (wrapperPC base 0x6a) := by
    rw [show out.mem = args.mem.writeSize .q (args.regs.get .rsp - 8#64) (wrapperPC base 0x6a) from setup.memory,
      stack, show args.mem = _ from argMem, written]
  have outSP : out.regs.get .rsp = wrapperStack s - 8#64 := setup.stack.trans (congrArg (· - 8#64) stack)
  have arg (r : GPR) (keep : r ≠ .rsp) : out.regs.get r = args.regs.get r := preserve r keep
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, outSP, ?_, ?_, ?_, ?_, setup.live, setup.pc⟩
  · rw [arg .rdi (by decide), show args.regs = _ from argRegs, mirrors .rsp, expanded.stack]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [arg .rsi (by decide), show args.regs = _ from argRegs, mirrors .rbp, expanded.counter]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [arg .rdx (by decide), show args.regs = _ from argRegs, offset, mirrors .r12, expanded.input, wrapperSource]
    simp (config := {decide := true}) [Regs.get_set_same, Regs.get_set_ne, BitVec.add_comm]
  · rw [arg .rcx (by decide), show args.regs = _ from argRegs, mirrors .r13, expanded.target, wrapperTarget]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [arg .r8 (by decide), show args.regs = _ from argRegs, mirrors .r14, expanded.count]
    simp (config := {decide := true}) only [Regs.get_set_same, Regs.get_set_ne]
  · rw [arg .r9 (by decide), show args.regs = _ from argRegs, Regs.get_set_same]
  · rw [outSP, memory, readSize_writeSize_q]
  · intro r
    have value : encryptReadPlanes out (wrapperScheduleSlot s r) = encryptReadPlanes cipher (wrapperScheduleSlot s r) := by
      funext i
      unfold encryptReadPlanes
      rw [memory]
      apply Mem.readN_congr _ _ _ 8
      intro j hj
      exact (store64_outside _ _ _ _ (key_outside_call s r i ⟨j,hj⟩)).trans
        (header_outside _ _ _ (access.tableOutsideHeader r i ⟨j,hj⟩))
    exact value.trans (expanded.schedule r)
  · exact memory
  · intro p away
    rw [memory]
    exact (store64_outside _ _ _ _ (wrapper_call_slot _ _ away.work)).trans
      ((header_outside _ _ _ away.header).trans (expanded.frame p away.table away.work))

set_option maxRecDepth 8192 in
private theorem wrapper_ready_from_expanded (base : Val) (s cipher : Cpu) (key : AES128Key)
    (expanded : WrapperExpandedResult base s cipher key) (access : WrapperIOAccess base s) :
    WrapperReadyEffect base s cipher (wrapperXorEntry (execute wrapperHeaderCode cipher)) key := by
  have formula := wrapper_header_effect cipher expanded.live
  generalize execute wrapperHeaderCode cipher = header at formula ⊢
  have alive : header.ms = none := (congrArg Cpu.ms formula).trans expanded.live
  have atArgs : header.rip = wrapperPC base 0x4d := by
    have cursor : header.rip = cipher.rip + 12#64 := congrArg Cpu.rip formula
    rw [cursor, expanded.pc]
    exact wrapper_pc_plus base 0x41 12
  have args := wrapper_xor_args_effect header alive
  have call := wrapper_xor_call_effect base header alive atArgs access.helper
  dsimp only at args call
  generalize execute wrapperXorArgs header = staged at args call
  generalize wrapperXorEntry header = ready at call ⊢
  exact wrapper_ready_compose base s cipher header staged ready key access expanded formula args.1 args.2.1 call.1 call.2

theorem wrapper_ready_effect (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none) (pc : s.rip = wrapperPC base 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat) (access : WrapperIOAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (atByte (s.regs.get .rdi) i.val) = key[i].toBitVec) :
    WrapperReadyResult base s (wrapperReady s) key :=
  wrapper_ready_from_expanded base s (wrapperExpanded s) key (wrapper_expand_effect base s key live pc room access.expand encoded) access

end Crypto.AES128CTR.X86_64
