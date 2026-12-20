import Proofs.BlsFastAggregateVerifyCached.X86LocateReplay

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsXmd.X86_64 (addRR addRM record rd Granted)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

def inputAt (s : Cpu) (i : Val) :=
  s.regs.get .rbx + i * s.mem.readSize .q (s.regs.get .r12+8)
def slotAt (s : Cpu) (i : Val) :=
  s.regs.get .r12 + s.mem.readSize .q (s.regs.get .r12+16) + i * 152

def addressRows (s : Cpu) :=
  [[],[rd (s.regs.get .r12 + 8)],[],[],[rd (s.regs.get .r12 + 16)],[]]

def prefetch (p : Val) : DataAccess := ⟨false,p,1⟩
def hintRows (s : Cpu) :=
  let key := inputAt s (s.regs.get .rcx)
  let slot := slotAt s (s.regs.get .rcx)
  [[],[rd (s.regs.get .r12 + 8)],[],[prefetch key],[prefetch (key+40)],[],
   [rd (s.regs.get .r12 + 16)],[],[prefetch slot],[prefetch (slot+64)],
   [prefetch (slot+128)],[prefetch (slot+144)]]

structure Kept (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  live : t.ms = none
  direction : t.flags.df = s.flags.df
  stack : t.regs.get .rsp = s.regs.get .rsp
  keys : t.regs.get .rbx = s.regs.get .rbx
  index : t.regs.get .rbp = s.regs.get .rbp
  cache : t.regs.get .r12 = s.regs.get .r12
  work : t.regs.get .r13 = s.regs.get .r13
  current : t.regs.get .rax = s.regs.get .rax

theorem address_state (s : Cpu) (live : s.ms = none) :
    Kept s (execute addresses s) ∧ (execute addresses s).rip = s.rip + 27#64 ∧
    (execute addresses s).regs.get .r14 = inputAt s (s.regs.get .rax) ∧
    (execute addresses s).regs.get .r15 = slotAt s (s.regs.get .rax) := by
  simp (disch := exact live) only [addresses,execute,List.foldl_cons,List.foldl_nil,mov_effect,stride_effect,addRR,slot_effect,addRM,fromReg,product,Cpu.undefBit]
  refine ⟨?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [live,Regs.get_set_ne,Flags.add,Flags.fromResult,Flags.mulFlags]
  · simp (config := {decide := true}) [Regs.get_set_ne,inputAt,slotAt,BitVec.add_assoc]
    all_goals simp [BitVec.add_comm,BitVec.add_assoc]

theorem address_rows (s : Cpu) (live : s.ms = none) :
    locateRows addresses s = addressRows s := by
  simp (disch := exact live) only [addresses,locateRows,mov_effect,stride_effect,addRR,slot_effect,addRM,fromReg,product,Cpu.undefBit]
  simp (config := {decide := true}) [locateData,addressRows,Regs.get_set_ne,
    mulStride,mulSlot,fromReg,BitVec.add_comm]

theorem address_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 373#64) (live : s.ms = none)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base auth)
    (perm : ∀ d ∈ (addressRows s).flatten, Granted auth d) :
    LinkedReplay (locateFamily fast base) auth s (record s.rip addresses (addressRows s))
      (execute addresses s) := by
  rw [← address_rows s live] at perm ⊢
  exact locate_replay (addresses_checked fast) address_form pc live image code perm

theorem hint_state (s : Cpu) (live : s.ms = none) :
    Kept s (execute hintCode s) ∧ (execute hintCode s).rip = s.rip + 55#64 := by
  simp (disch := exact live) only [hintCode,execute,List.foldl_cons,List.foldl_nil,mov_effect,stride_effect,addRR,slot_effect,addRM,fromReg,hint_effect,product,Cpu.undefBit]
  refine ⟨?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [live,Regs.get_set_ne,Flags.add,Flags.fromResult,Flags.mulFlags]
  · simp [BitVec.add_assoc]

theorem hint_rows (s : Cpu) (live : s.ms = none) :
    locateRows hintCode s = hintRows s := by
  simp (disch := exact live) only [hintCode,locateRows,mov_effect,stride_effect,addRR,slot_effect,addRM,fromReg,hint_effect,product,Cpu.undefBit]
  simp (config := {decide := true}) [locateData,hintRows,Regs.get_set_ne,
    inputAt,slotAt,hint,prefetch,BitVec.add_assoc,mulStride,mulSlot,fromReg,BitVec.add_comm]

theorem hint_linked {fast : Bool} {base : Val} {auth : Authority} {s : Cpu}
    (pc : s.rip = base + 318#64) (live : s.ms = none)
    (image : loaded (bytes fast) base s) (code : CodeAuthority (bytes fast) base auth)
    (perm : ∀ d ∈ (hintRows s).flatten, Granted auth d) :
    LinkedReplay (locateFamily fast base) auth s (record s.rip hintCode (hintRows s))
      (execute hintCode s) := by
  rw [← hint_rows s live] at perm ⊢
  exact locate_replay (hints_checked fast) hint_form pc live image code perm

#print axioms address_state
#print axioms address_rows
#print axioms address_linked
#print axioms hint_state
#print axioms hint_rows
#print axioms hint_linked

end Crypto.BlsFastAggregateVerifyCached.X86_64
