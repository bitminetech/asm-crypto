import Proofs.BlsPsi.X86MulResult
import Proofs.BlsPsi.ARMCoordinateInputs

namespace Crypto.BlsPsi.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_outside)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copyWord)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree read_field_written)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.BlsPsi2 (readCoordinate coefficientNeg)
open Crypto.BlsPsi.ARM64 (copy_fields)

def WordKept (s t : Cpu) : Prop :=
  ∀ r : GPR, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r

private theorem copy_word_keeps (s : Cpu) (live : s.ms = none) : WordKept s (execute copyWord s) := by
  intro r otherA otherC otherD
  simp only [copyWord,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_mem .q .rax _ live rfl, step_mov_mem_reg .q _ .rax (by exact live) rfl,
    lea_reg _ .rcx .rcx 8 4 (by exact live),lea_reg _ .rdx .rdx 8 4 (by exact live)]
  simp only [Regs.get_set_ne _ _ _ _ otherA.symm,Regs.get_set_ne _ _ _ _ otherC.symm,
    Regs.get_set_ne _ _ _ _ otherD.symm]

private theorem copy_keeps {a : Authority} {s : Cpu} (live : s.ms = none) (rights : CopyRights a s)
    (n : Nat) (fits : n ≤ 6) :
    WordKept s (execute (List.replicate n copyWord).flatten s) := by
  induction n with
  | zero => intro r _ _ _; rfl
  | succ n ih =>
    let mid := execute (List.replicate n copyWord).flatten s
    have packed := BlsFp2Mul.X86_64.copy_six s live rights.target rights.source (.inr rights.distinct) n (by omega)
    intro r a b c
    rw [List.replicate_succ',List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,
      Crypto.Poly1305.X86_64.execute_append]
    exact (copy_word_keeps mid packed.live r a b c).trans (ih (by omega) r a b c)

theorem real_copy_keeps {base : Val} {c : Invocation base} {s : Cpu} (y : Bool)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64) (live : s.ms = none) :
    WordKept s (execute (realCode y) s) := by
  have args := real_arguments y s live
  intro r a b d
  rw [realCode,Crypto.Poly1305.X86_64.execute_append]
  exact (copy_keeps args.live (real_copy_rights (c := c) y sp live) 6 (by decide) r a b d).trans (args.saved r b d)

def realTemporaryValid {base : Val} (c : Invocation base) : (realTemporary c.cpu).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide)

structure ConjugateReady {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = base+BitVec.ofNat 64 (realSite y)
  sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  live : s.ms = none
  reduced : BlsFp6Mul.reduced (readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base)
  pool : readWords (byteView s.mem) (negatePool base).base = BlsFpNeg.modulusWords
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

def copied (y : Bool) (s : Cpu) := execute (realCode y) s
def negChild (base : Val) (y : Bool) (s : Cpu) := negateCPU base y (copied y s)

structure ConjugateEntry {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  copy : LinkedReplay (wrapper base) c.authority s (localTrace (realCode y) s) (copied y s)
  dispatch : LinkedReplay (wrapper base) c.authority (copied y s) (negateTrace y (copied y s)) (negChild base y s)
  placed : NegPlaced c y (negChild base y s)
  admitted : NegCall (Child.negX.base base) c.authority (negChild base y s)
  real : readWords (byteView (negChild base y s).mem) (realTemporary c.cpu).base =
    readWords (byteView s.mem) (workCoordinate c.cpu y).base
  imaginary : BlsFpNeg.X86_64.memoryWords (negChild base y s) (BlsFpNeg.X86_64.inputAddr (negChild base y s)) =
    readWords (byteView s.mem) ((workCoordinate c.cpu y).base+48#64)
  outside : ∀ p, ¬(realTemporary c.cpu).Contains p → ¬(callSlot c.cpu).Contains p →
    (byteView (negChild base y s).mem).cells p = (byteView s.mem).cells p

private theorem limbs_view (s : Cpu) (p : Val) :
    BlsFpNeg.X86_64.memoryWords s p = readWords (byteView s.mem) p := by
  simp only [BlsFpNeg.X86_64.memoryWords,readWords,Crypto.X86_64.byteView_read64]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem conjugate_entry {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (r : ConjugateReady c y s) : ConjugateEntry c y s := by
  let mid := copied y s
  let child := negChild base y s
  have rights := real_copy_rights (c := c) y r.sp r.live
  let prep := execute (realSetup y) s
  have args : RealArguments y s prep := real_arguments y s r.live
  have shape := real_copied y s r.live (args.target ▸ rights.target) (args.source ▸ rights.source)
    (args.target ▸ args.source ▸ rights.distinct)
  have copiedPath := real_copy_linked r.pc r.live (r.code .wrapper) (c.rights .wrapper) rights
  have pc : mid.rip = base+BitVec.ofNat 64 (negateSite y) := shape.pc.trans (by
    rw [r.pc,BitVec.add_assoc]; cases y <;> rfl)
  have sp : mid.regs.get .rsp = c.cpu.regs.get .rsp-344#64 := shape.stack.trans r.sp
  have linkedCode (i : Image) := copiedPath.keeps_code (c.rights i) (r.code i)
  obtain ⟨call,placed⟩ := negate_dispatch y pc shape.live sp linkedCode
  have work : (workCoordinate c.cpu y).base = s.regs.get .rsp+coordinateOffset y := by
    rw [r.sp,workCoordinate,scratch_shape]; cases y <;> rfl
  have tmp : (realTemporary c.cpu).base = s.regs.get .rsp+192#64 := by
    rw [r.sp,realTemporary,scratch_shape]; rfl
  have memory : byteView mid.mem = copyWords (byteView s.mem) (realTemporary c.cpu).base
      (workCoordinate c.cpu y).base 6 := by rw [tmp,work]; exact shape.memory
  have atSlot : (execute (negateSetup y) mid).regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    rw [negate_setup y mid shape.live]
    simp (config := {decide := true}) only [Regs.get_set_ne,sp,callSlot_start]
  have childMem : child.mem = mid.mem.writeSize .q (callSlot c.cpu).base ((negSite y).resume base) := by
    change (execute (negateSetup y) mid).mem.writeSize .q
      ((execute (negateSetup y) mid).regs.get .rsp-8#64) ((negSite y).resume base) = _
    rw [atSlot,negate_setup y mid shape.live]
  have duringCall (p : Val) (outside : ¬(callSlot c.cpu).Contains p) :
      (byteView child.mem).cells p = (byteView mid.mem).cells p := by
    change some (none,child.mem.read p) = some (none,mid.mem.read p)
    apply congrArg (fun b => some (none,b))
    rw [childMem]
    exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ p
      (caller_outside_delta _ (callSlot_valid c) p outside)
  have kept (p : Val) (outsideTmp : ¬(realTemporary c.cpu).Contains p) (outsideSlot : ¬(callSlot c.cpu).Contains p) :
      (byteView child.mem).cells p = (byteView s.mem).cells p := by
    refine (duringCall p outsideSlot).trans ?_
    rw [memory]
    have valid : (copiedRegion (realTemporary c.cpu).base 6).Valid := realTemporaryValid c
    exact copied_outside _ _ _ _ valid p outsideTmp
  have tmpInside (p : Val) : (realTemporary c.cpu).Contains p → (scratch c.cpu).Contains p :=
    regionSlice_inside _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide) p
  have real := read_field_agree (realTemporary c.cpu).base (realTemporaryValid c)
    (fun p h => duringCall p (fun clash => callSlot_temporary c p ⟨clash,tmpInside p h⟩))
  rw [memory,copy_fields,read_field_written] at real
  have imagBase : (workImag c.cpu y).base = (workCoordinate c.cpu y).base+48#64 := by
    rw [workImag_shape,workCoordinate,scratch_shape]
    cases y <;> rfl
  have apart : (workImag c.cpu y).Disjoint (realTemporary c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by cases y <;> decide)
      (by change 192+48 ≤ 288; decide)
  have imagInside (p : Val) : (workImag c.cpu y).Contains p → (scratch c.cpu).Contains p :=
    regionSlice_inside _ _ _ (scratch_valid c) (by change (if y then 96 else 0)+48+48 ≤ 288; cases y <;> decide) p
  have same := read_field_agree (workImag c.cpu y).base (workImag_valid c y)
    (fun p h => kept p (fun clash => apart p ⟨h,clash⟩) (fun clash => callSlot_temporary c p ⟨clash,imagInside p h⟩))
  have imag : BlsFpNeg.X86_64.memoryWords child (BlsFpNeg.X86_64.inputAddr child) =
      readWords (byteView s.mem) ((workCoordinate c.cpu y).base+48#64) := by
    rw [limbs_view,show BlsFpNeg.X86_64.inputAddr child = _ from congrArg Region.base placed.source,same,imagBase]
  have pool := read_field_agree (negatePool base).base c.negatePoolValid (fun p h => by
    have held : (scope base c.cpu).shared p := .inr (.inl (.inr (.inr (.inr (.inl h)))))
    exact kept p (fun clash => c.separated p (.inr (work_inside c (tmpInside p clash))) held)
      (fun clash => c.separated p (.inr (callSlot_inside c p clash)) held))
  have childPlaced : NegPlaced c y child := placed
  have admitted := negate_inputs childPlaced (by rw [limbs_view,pool]; exact r.pool)
    (by rw [imag]; exact r.reduced.2)
  exact ⟨copiedPath,call,placed,admitted,real,imag,kept⟩

structure Conjugated {base : Val} (c : Invocation base) (y : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base+BitVec.ofNat 64 (multiplySite y)
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  live : t.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) t
  saved : ∀ i : Fin 6, t.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i)
  value : readCoordinate (byteView t.mem) (temporary c.cpu).base =
    conjugate (readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base)
  outside : ∀ p, ¬(temporary c.cpu).Contains p → ¬(callSlot c.cpu).Contains p →
    (byteView t.mem).cells p = (byteView s.mem).cells p

set_option maxRecDepth 16500 in
set_option maxHeartbeats 6500000 in
theorem conjugation_result {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (ready : ConjugateReady c y s) (entry : ConjugateEntry c y s) :
    Conjugated c y s (negated (negChild base y s)) := by
  let mid := copied y s
  let child := negChild base y s
  let out := negated child
  have effect : NegEffect child out := neg_effect entry.admitted
  have result := negate_returned entry.placed entry.admitted
  have memory : byteView out.mem = writeWords (byteView child.mem) (imagTemporary c.cpu).base
      (BlsFpNeg.X86_64.answer child) := by
    have target : BlsFpNeg.X86_64.resultAddr child = (imagTemporary c.cpu).base :=
      congrArg Region.base entry.placed.target
    rw [effect.mem,BlsFpNeg.X86_64.writeWords,target]
    rfl
  have nonTarget (p : Val) (no : ¬(imagTemporary c.cpu).Contains p) :
      (byteView out.mem).cells p = (byteView child.mem).cells p := by
    rw [show byteView out.mem = _ from memory,writeWords]
    exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ (caller_outside_delta _ (imagTemporary_valid c) _ no)
  have sep : (realTemporary c.cpu).Disjoint (imagTemporary c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by decide) (by change 240+48 ≤ 288; decide)
  have real : readWords (byteView out.mem) (realTemporary c.cpu).base =
      readWords (byteView s.mem) (workCoordinate c.cpu y).base :=
    (read_field_agree _ (realTemporaryValid c) (fun p h => nonTarget p (fun collide => sep p ⟨h,collide⟩))).trans entry.real
  have imag : (readWords (byteView out.mem) (imagTemporary c.cpu).base).value =
      coefficientNeg ((readWords (byteView s.mem) ((workCoordinate c.cpu y).base+48#64)).value) := by
    have answer := effect.value
    have agreement : BlsFpNeg.X86_64.input child =
        readWords (byteView s.mem) ((workCoordinate c.cpu y).base+48#64) := entry.imaginary
    unfold BlsFpNeg.Result at answer
    rw [← BlsFpNeg.neg_mask_eq_reference _ (by simpa only [BlsFpNeg.Valid,BlsFpNeg.ofLE_words] using entry.admitted.valid),
      BlsFpNeg.ofLE_words,BlsFpNeg.ofLE_words] at answer
    rw [show byteView out.mem = _ from memory,read_field_written,answer,agreement]
    rfl
  have code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) out := result.loaded
  have copyOnce : RealCopied y s mid := by
    have rights := real_copy_rights (c := c) y ready.sp ready.live
    have args := real_arguments y s ready.live
    exact real_copied y s ready.live (args.target ▸ rights.target) (args.source ▸ rights.source)
      (args.target ▸ args.source ▸ rights.distinct)
  have keeps : ∀ i : Fin 6, out.regs.get (Crypto.X86_64.savedReg i) = s.regs.get (Crypto.X86_64.savedReg i) := by
    intro i
    have save1 := effect.regs i
    have save2 : child.regs.get (Crypto.X86_64.savedReg i) = mid.regs.get (Crypto.X86_64.savedReg i) := by
      change (((execute (negateSetup y) mid).regs).set .rsp _).get (Crypto.X86_64.savedReg i) = _
      rw [Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide),negate_setup y mid copyOnce.live]
      rw [Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide),Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide)]
    exact save1.trans (save2.trans (real_copy_keeps (c := c) y ready.sp ready.live _
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide)))
  refine ⟨result.pc.trans (by cases y <;> rfl),result.sp,result.live,code,keeps,?_,?_⟩
  · change readCoordinate (byteView out.mem) (temporary c.cpu).base = _
    rw [Crypto.BlsPsi.ARM64.coefficient_value]
    have low : (temporary c.cpu).base = (realTemporary c.cpu).base := rfl
    have high : (temporary c.cpu).base+48#64 = (imagTemporary c.cpu).base := by
      change (scratch c.cpu).base+192#64+48#64 = (scratch c.cpu).base+240#64
      rw [BitVec.add_assoc]; rfl
    rw [high,low,real,imag]
    rfl
  · intro p avoidTemp avoidSlot
    have valid : (temporary c.cpu).Valid := (mul_windows c y).right
    have low : realTemporary c.cpu = Crypto.HMACSHA256.regionSlice (temporary c.cpu) 0 48 := by
      simp [realTemporary,temporary,Crypto.HMACSHA256.regionSlice,BitVec.add_zero]
    have high : imagTemporary c.cpu = Crypto.HMACSHA256.regionSlice (temporary c.cpu) 48 48 := by
      simp only [imagTemporary,temporary,Crypto.HMACSHA256.regionSlice,BitVec.add_assoc]
      rfl
    exact (nonTarget p (fun h => avoidTemp (regionSlice_inside _ _ _ valid
      (by change 48+48 ≤ 96; decide) p (high ▸ h)))).trans
      (entry.outside p (fun h => avoidTemp (regionSlice_inside _ _ _ valid
        (by change 0+48 ≤ 96; decide) p (low ▸ h))) avoidSlot)

end Crypto.BlsPsi.X86_64
