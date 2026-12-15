import Proofs.BlsKeyCacheFill.X86ScanPath

namespace Crypto.BlsKeyCacheFill.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (execute_append)
set_option maxRecDepth 23000
set_option maxHeartbeats 280000

variable {s t u : Cpu} {r : Request} {i : Nat}


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect move_effect lea_word_effect localAccesses)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq parent_trace_append parent_trace_length)
set_option maxHeartbeats 280000

theorem compare_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (key : s.regs.get .r14 = t.regs.get .r14) (entry : s.regs.get .r15 = t.regs.get .r15)
    (off : Val) (width : Nat) :
    parentTrace (compareWord off width) s = parentTrace (compareWord off width) t := by
  simp only [compareWord,parentTrace,observes_eq]
  rw [load_word_effect _ _ _ _ _ ls,load_word_effect _ _ _ _ _ lt,
    xor_memory_effect _ _ _ _ _ (by exact ls),xor_memory_effect _ _ _ _ _ (by exact lt)]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes,pc,key,entry]

theorem comparison_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (key : s.regs.get .r14 = t.regs.get .r14)
    (entry : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace compareKey s = parentTrace compareKey t := by
  have h0 := compare_initial s ls
  have k0 := compare_initial t lt
  have p0 := congrArg (fun p => p+2#64) pc
  have e0 := compare_public h0.live k0.live (h0.rip.trans (p0.trans k0.rip.symm))
    (h0.key.trans (key.trans k0.key.symm)) (h0.entry.trans (entry.trans k0.entry.symm)) 0 3
  have h1 := h0.stepWord 0 3
  have k1 := k0.stepWord 0 3
  have p1 := congrArg (fun p => p+4#64+BitVec.ofNat 64 3+3#64) p0
  have e1 := compare_public h1.live k1.live (h1.rip.trans (p1.trans k1.rip.symm))
    (h1.key.trans (key.trans k1.key.symm)) (h1.entry.trans (entry.trans k1.entry.symm)) 8 4
  have h2 := h1.stepWord 8 4
  have k2 := k1.stepWord 8 4
  have p2 := congrArg (fun p => p+4#64+BitVec.ofNat 64 4+3#64) p1
  have e2 := compare_public h2.live k2.live (h2.rip.trans (p2.trans k2.rip.symm))
    (h2.key.trans (key.trans k2.key.symm)) (h2.entry.trans (entry.trans k2.entry.symm)) 16 4
  have h3 := h2.stepWord 16 4
  have k3 := k2.stepWord 16 4
  have p3 := congrArg (fun p => p+4#64+BitVec.ofNat 64 4+3#64) p2
  have e3 := compare_public h3.live k3.live (h3.rip.trans (p3.trans k3.rip.symm))
    (h3.key.trans (key.trans k3.key.symm)) (h3.entry.trans (entry.trans k3.entry.symm)) 24 4
  have h4 := h3.stepWord 24 4
  have k4 := k3.stepWord 24 4
  have p4 := congrArg (fun p => p+4#64+BitVec.ofNat 64 4+3#64) p3
  have e4 := compare_public h4.live k4.live (h4.rip.trans (p4.trans k4.rip.symm))
    (h4.key.trans (key.trans k4.key.symm)) (h4.entry.trans (entry.trans k4.entry.symm)) 32 4
  have h5 := h4.stepWord 32 4
  have k5 := k4.stepWord 32 4
  have p5 := congrArg (fun p => p+4#64+BitVec.ofNat 64 4+3#64) p4
  have e5 := compare_public h5.live k5.live (h5.rip.trans (p5.trans k5.rip.symm))
    (h5.key.trans (key.trans k5.key.symm)) (h5.entry.trans (entry.trans k5.entry.symm)) 40 4
  have h6 := h5.stepWord 40 4
  have k6 := k5.stepWord 40 4
  have p6 := congrArg (fun p => p+4#64+BitVec.ofNat 64 4+3#64) p5
  have first : parentTrace compareStart s = parentTrace compareStart t := by
    simp only [compareStart,parentTrace,pc];rfl
  have last (x y : Cpu) (eq : x.rip = y.rip) : parentTrace compareEnd x = parentTrace compareEnd y := by
    simp only [compareEnd,parentTrace,eq];rfl
  have endEq := last _ _ (h6.rip.trans (p6.trans k6.rip.symm))
  simp only [compare_bytes,parent_trace_append,execute_append]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (first) e0) e1) e2) e3) e4) e5) endEq

theorem address_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (cache : s.regs.get .r12 = t.regs.get .r12) :
    parentTrace addresses s = parentTrace addresses t := by
  have obs (u : Cpu) (live : u.ms = none) : parentTrace addresses u =
      [(u.rip,addresses[0]!,[⟨false,u.regs.get .r12+8,8⟩]),(u.rip+5#64,addresses[1]!,[]),
       (u.rip+9#64,addresses[2]!,[]),(u.rip+12#64,addresses[3]!,[]),
       (u.rip+18#64,addresses[4]!,[]),(u.rip+22#64,addresses[5]!,[⟨false,u.regs.get .r12+16,8⟩]),
       (u.rip+27#64,addresses[6]!,[])] := by
    simp only [addresses,parentTrace,observes_eq]
    rw [load_word_effect _ _ _ _ _ live,multiply _ .r14 .rbp (by exact live),
      add_register _ .r14 .rbx (by exact live),size_effect _ (by exact live),
      multiply _ .r15 .rbp (by exact live),offset_effect _ (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,loadWord,fromReg,Ea.addr,Ea.offset,
      Regs.get_set_ne,Size.bytes,BitVec.add_comm]
    bv_omega
  rw [obs s ls,obs t lt,pc,cache]

theorem status_public (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (entry : s.regs.get .r15 = t.regs.get .r15) :
    parentTrace statusGate s = parentTrace statusGate t := by
  have test (s : Cpu) (live : s.ms = none) : step ⟨.bin .cmp .q (.mem (fromReg .r15 0)) (.imm 0),4⟩ s =
      {s with flags := Flags.sub .q (tag s) 0 s.flags,rip := s.rip + 4#64} := by
    simp [tag,fromReg,step,Cpu.stopped,live,Cpu.readOperand,Cpu.setFlags,Cpu.setRip,
      wellFormed2,Operand.isMem,Cpu.readMem,Ea.addr,Ea.offset]
  simp only [statusGate,parentTrace,observes_eq,test _ ls,test _ lt]
  simp [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,pc,entry]

theorem end_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace checkEnd s = parentTrace checkEnd t := by
  rw [bounds_bytes.2.2.2]
  simp only [parentTrace,cmp_effect _ _ _ ls,cmp_effect _ _ _ lt,pc]
  rfl

theorem next_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace iterate s = parentTrace iterate t := by
  rw [store_bytes.2.2.2]
  simp only [parentTrace,step_inc_reg _ _ ls,step_inc_reg _ _ lt,pc]
  rfl

theorem launch_public (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    launchTrace s = launchTrace t ∧ (launchTrace s).length = 3 := by
  obtain ⟨a,_,p,_⟩ := prepare_effect s ls
  obtain ⟨d,_,q,_⟩ := prepare_effect t lt
  unfold launchTrace Child.events
  rw [p,q,a.stack,d.stack,sp,pc,validateArgs_bytes]
  simp only [parentTrace,move_effect _ _ _ ls,move_effect _ _ _ lt,pc]
  exact ⟨rfl,rfl⟩

theorem scan_bound (s : Cpu) : (scanTrace s).length ≤ 31 := by
  unfold scanTrace
  split <;> simp only [List.length_append,List.length_nil,parent_trace_length] <;> decide +kernel

end Crypto.BlsKeyCacheFill.X86_64
