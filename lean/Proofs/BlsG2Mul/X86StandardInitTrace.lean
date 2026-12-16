import Proofs.BlsG2Mul.X86StandardInfinity
open Crypto.BlsG1Mul.Standard.X86_64 (copyOneLimb copyOne copy_one_limb_effect)
open Crypto.BlsG1Add.Standard.X86_64 (zero_limb_effect)
namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsG1Add.Standard.X86_64 (loadLimb storeLimb load_limb store_limb copyAddress
  load_limb_access store_limb_access fillZ fill_z zeroLimb clearEax WriteWord)
open Crypto.BlsG1Double (pointRegion)
open Crypto.X86_64 (Event)
set_option maxRecDepth 18000
set_option maxHeartbeats 3800000

theorem parent_trace_append (a b : List Instr) (s : Cpu) :
    parentTrace (a ++ b) s = parentTrace a s ++ parentTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [List.cons_append, parentTrace, execute, List.foldl_cons, ih]

private theorem load_observes (s : Cpu) (i : Nat) :
    Crypto.P256.PointMul.X86_64.observes s (loadLimb i) = some [⟨false,copyAddress s i,8⟩] := by
  rw [observes_eq]
  exact load_limb_access s i

private theorem store_observes (s : Cpu) (dst : GPR) (off : Val) (len : Nat) :
    Crypto.P256.PointMul.X86_64.observes s (storeLimb dst off len) =
      some [⟨true,s.regs.get dst+off,8⟩] := by
  rw [observes_eq]
  exact store_limb_access s dst off len

private theorem one_limb_trace (s : Cpu) (i : Nat) (live : s.ms = none) :
    parentTrace (copyOneLimb i) s =
      [(s.rip, loadLimb i, [⟨false,copyAddress s i,8⟩]),
       (s.rip+BitVec.ofNat 64 (if i = 0 then 3 else 4),
        storeLimb .rdx (BitVec.ofNat 64 (8 * i)) (if i = 0 then 3 else 4),
        [⟨true,s.regs.get .rdx+BitVec.ofNat 64 (8 * i),8⟩])] := by
  simp only [copyOneLimb, parentTrace, load_observes, store_observes, Option.getD_some]
  rw [load_limb _ _ live]
  simp (config := {decide := true}) [Regs.get_set_ne]

private theorem zero_limb_trace (s : Cpu) (live : s.ms = none) :
    parentTrace zeroLimb s =
      [(s.rip,storeLimb .rcx 0#64 3,[⟨true,s.regs.get .rcx,8⟩]),
       (s.rip+3#64,⟨.lea .q .rcx (fromReg .rcx 8#64),4⟩,[])] := by
  simp only [zeroLimb,parentTrace,store_observes,Option.getD_some,BitVec.add_zero]
  rw [store_limb _ _ _ _ live]
  rfl


theorem parent_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [parentTrace,List.length_cons,ih]

namespace InitSite

structure SameSetup (s t : Cpu) : Prop where
  ls : s.ms = none
  lt : t.ms = none
  pc : s.rip = t.rip
  sp : s.regs.get .rsp = t.regs.get .rsp

variable {s t : Cpu}

private theorem sameCopy (a : SameSetup s t)
    (x : s.regs.get .rcx = t.regs.get .rcx) (y : s.regs.get .rdx = t.regs.get .rdx) (n : Nat) :
    let u := execute (copyOne n) s
    let v := execute (copyOne n) t
    parentTrace (copyOne n) s = parentTrace (copyOne n) t ∧ SameSetup u v ∧
    u.regs.get .rcx = v.regs.get .rcx ∧ u.regs.get .rdx = v.regs.get .rdx := by
  induction n with
  | zero => exact ⟨rfl,a,x,y⟩
  | succ n ih =>
    obtain ⟨ev,h,l,r⟩ := ih
    simp only [copyOne,parent_trace_append,execute_append,ev,one_limb_trace _ _ h.ls,one_limb_trace _ _ h.lt,
      copyAddress,copy_one_limb_effect _ _ h.ls,copy_one_limb_effect _ _ h.lt]
    refine ⟨?_,⟨h.ls,h.lt,?_,?_⟩,?_,?_⟩ <;>
      simp (config := {decide := true}) [h.pc,h.sp,l,r,Regs.get_set_ne]

private theorem sameZeros (a : SameSetup s t) (x : s.regs.get .rcx = t.regs.get .rcx) (n : Nat) :
    let u := execute (fillZ n) s
    let v := execute (fillZ n) t
    parentTrace (fillZ n) s = parentTrace (fillZ n) t ∧ SameSetup u v ∧ u.regs.get .rcx = v.regs.get .rcx := by
  induction n with
  | zero => exact ⟨rfl,a,x⟩
  | succ n ih =>
    obtain ⟨ev,h,l⟩ := ih
    simp only [fillZ,parent_trace_append,execute_append,ev,zero_limb_trace _ h.ls,zero_limb_trace _ h.lt,
      zero_limb_effect _ h.ls,zero_limb_effect _ h.lt]
    refine ⟨?_,⟨h.ls,h.lt,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [h.pc,h.sp,l,Regs.get_set_ne,Regs.get_set_same]

private theorem sameOne (k : InitSite) (b : Bool) (a : SameSetup s t) :
    parentTrace (k.onePhase b) s = parentTrace (k.onePhase b) t ∧
    SameSetup (execute (k.onePhase b) s) (execute (k.onePhase b) t) := by
  let base := s.rip - BitVec.ofNat 64 (k.pos b)
  have ip : s.rip = base + BitVec.ofNat 64 (k.pos b) := (BitVec.sub_add_cancel ..).symm
  have x := one_setup base s k b a.ls ip
  have y := one_setup base t k b a.lt (a.pc.symm.trans ip)
  have start : SameSetup (execute (k.oneSetup b) s) (execute (k.oneSetup b) t) :=
    ⟨x.2.2.2.2.2,y.2.2.2.2.2,by rw [x.2.2.2.1,y.2.2.2.1,a.pc],by rw [x.2.2.1,y.2.2.1,a.sp]⟩
  have z := sameCopy start (x.1.trans y.1.symm) (by rw [x.2.1,y.2.1,a.sp]) 6
  simp only [onePhase,parent_trace_append,execute_append]
  refine ⟨congrArg₂ (· ++ ·) ?_ z.1,z.2.1⟩
  cases k <;> cases b <;>
    simp (config := {decide := true}) [oneSetup,parentTrace,observes_eq,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      step,Op.lockIllegal,Operand.locked,Cpu.stopped,a.ls,a.lt,Cpu.setRip,Cpu.setReg,a.pc]

private theorem sameZero (k : InitSite) (b : Bool) (a : SameSetup s t) :
    parentTrace (k.zeroPrep b) s = parentTrace (k.zeroPrep b) t ∧
    SameSetup (execute (k.zeroPrep b) s) (execute (k.zeroPrep b) t) := by
  have x := zero_setup k b s a.ls
  have y := zero_setup k b t a.lt
  have start : SameSetup (execute (k.zeroSetup b) s) (execute (k.zeroSetup b) t) :=
    ⟨x.2.2.2.2.2,y.2.2.2.2.2,by rw [x.2.2.2.1,y.2.2.2.1,a.pc],by rw [x.2.2.1,y.2.2.1,a.sp]⟩
  have z := sameZeros start (by rw [x.1,y.1,a.sp]) (zcount b)
  simp only [zeroPrep,parent_trace_append,execute_append]
  refine ⟨congrArg₂ (· ++ ·) ?_ z.1,z.2.1⟩
  cases k <;> cases b <;>
    simp (config := {decide := true}) [zeroSetup,parentTrace,observes_eq,clearEax,
      Crypto.Poly1305.X86_64.localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,
      lea_reg,a.ls,a.lt,a.pc,Crypto.X86_64.operandAccess]

theorem events_public (k : InitSite) (a : SameSetup s t) : k.events s = k.events t := by
  have x := sameOne k false a
  have y := sameZero k false x.2
  have z := sameOne k true y.2
  have w := sameZero k true z.2
  exact congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) x.1 y.1) z.1) w.1

def steps (k : InitSite) := ((k.onePhase false).length + (k.zeroPrep false).length +
    (k.onePhase true).length) + (k.zeroPrep true).length

theorem length (k : InitSite) (u : Cpu) : (k.events u).length = k.steps := by
  simp only [events,steps,List.length_append,parent_length]

#print axioms events_public
end InitSite
end Crypto.BlsG2Mul.Standard.X86_64
