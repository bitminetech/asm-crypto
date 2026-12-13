import Proofs.BlsPsi.X86ADXNormalizeSetup

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask)
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.BlsFp12Conjugate (copiedRegion)

structure BeforeNormalize {base : Val} (c : Invocation base) (s : Cpu) (finite : Bool) : Prop where
  pc : s.rip = base+425#64
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  result : s.regs.get .rbx = c.cpu.regs.get .rsi
  point : s.regs.get .rbp = c.cpu.regs.get .rdi
  mask : s.regs.get .r13 = finiteMask finite
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

def normalizedCPU (s : Cpu) : Cpu := zeroMany (clearStart (normMany (normalStart s) 6)) 6

def normalizeTrace (s : Cpu) : List Event :=
  localTrace normalizeArgs s ++
    normalSchedule (s.rip+15#64) (s.regs.get .rsp+192#64) (s.rip+7#64+BitVec.ofInt 64 (x86ADXOneDelta-432)) 6 ++
    [(s.rip+61#64,moveAddress .rcx .rsp 240#64 8,[]),(s.rip+69#64,clearLo .rax,[])] ++
    clearSchedule (s.rip+71#64) (s.regs.get .rsp+240#64) 6

structure NormalizedCandidate {base : Val} (c : Invocation base) (s : Cpu) (finite : Bool) : Prop where
  execution : LinkedReplay (wrapper base) c.authority s (normalizeTrace s) (normalizedCPU s)
  ready : BeforeSelect c (normalizedCPU s) finite
  low : byteView (normMany (normalStart s) 6).mem = writeWords (byteView s.mem) (realTemporary c.cpu).base
    (fun i => (byteView s.mem).read64 ((oneArea base).base+BitVec.ofNat 64 (8 * i))) 6
  high : byteView (normalizedCPU s).mem = writeWords (byteView (normMany (normalStart s) 6).mem)
    (imagTemporary c.cpu).base (fun _ => 0#64) 6

private theorem word_in {r : Region} (valid : r.Valid) (size : r.bytes = 48)
    (i : Nat) (fits : i < 6) (w : Bool) (p : Val)
    (h : DataByte ⟨w,r.base + BitVec.ofNat 64 (8 * i),8⟩ p) : r.Contains p := by
  obtain ⟨j,jRoom,rfl⟩ := h
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change j < 8 at jRoom; omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem normalized_candidate {base : Val} {c : Invocation base} {s : Cpu} {finite : Bool}
    (b : BeforeNormalize c s finite) : NormalizedCandidate c s finite := by
  let begin := normalStart s
  let low := normMany begin 6
  let zero := clearStart low
  let out := zeroMany zero 6
  have args : begin = _ := normal_arguments s b.live
  have beginPC : begin.rip = s.rip+15#64 := congrArg Cpu.rip args
  have src : begin.regs.get .rcx = s.rip+7#64+BitVec.ofInt 64 (x86ADXOneDelta-432) := by
    rw [args,Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ .rcx),Regs.get_set_same,BitVec.add_assoc]
  have dst : begin.regs.get .rdx = s.regs.get .rsp+192#64 := by rw [args,Regs.get_set_same]
  have srcBase : begin.regs.get .rcx = (oneArea base).base := by
    rw [src,b.pc,oneArea,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have dstBase : begin.regs.get .rdx = (realTemporary c.cpu).base := by
    rw [dst,b.stack,realTemporary,scratch_shape]; rfl
  have srcShape : copiedRegion (begin.regs.get .rcx) 6 = oneArea base := by rw [srcBase]; rfl
  have dstShape : copiedRegion (begin.regs.get .rdx) 6 = realTemporary c.cpu := by rw [dstBase]; rfl
  have dstValid : (realTemporary c.cpu).Valid :=
    regionSlice_valid _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide)
  have targetInside (p : Val) (h : (realTemporary c.cpu).Contains p) : (frame c.cpu).Contains p :=
    work_inside c (regionSlice_inside _ _ _ (scratch_valid c) (by change 192+48 ≤ 288; decide) p h)
  have apart : (copiedRegion (begin.regs.get .rdx) 6).Disjoint (copiedRegion (begin.regs.get .rcx) 6) := by
    rw [dstShape,srcShape]
    exact fun p h => c.separated p (.inr (targetInside p h.1)) (.inr (.inl (.inr (.inl h.2))))
  have rd (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨false,begin.regs.get .rcx + BitVec.ofNat 64 (8 * i),8⟩ p) :
      canonical p = true ∧ c.authority.readable p := by
    rw [srcBase] at h
    exact c.readConstants p (.inr (.inl (word_in c.oneValid rfl i fits false p h)))
  have wr (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨true,begin.regs.get .rdx + BitVec.ofNat 64 (8 * i),8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [dstBase] at h
    exact c.writeStack p (targetInside p (word_in dstValid rfl i fits true p h))
  have p0 := normal_start_replay (c := c) b.pc b.live (b.code .wrapper)
  have live : begin.ms = none := (congrArg Cpu.ms args).trans b.live
  have startPC : begin.rip = base+440#64 := beginPC.trans (by rw [b.pc,BitVec.add_assoc]; rfl)
  have p1 := normalize_replay startPC (p0.keeps_code (c.rights .wrapper) (b.code .wrapper)) (c.rights .wrapper)
    live (dstShape.symm ▸ dstValid) (srcShape.symm ▸ c.oneValid) apart rd wr 6 (by decide)
  have n : Normalized begin low 6 := normalized_many begin live (dstShape.symm ▸ dstValid)
    (srcShape.symm ▸ c.oneValid) apart 6 (by decide)
  have lowPC : low.rip = s.rip+61#64 := n.pc.trans (by rw [beginPC,BitVec.add_assoc]; rfl)
  have lowSP : low.regs.get .rsp = s.regs.get .rsp := (n.stable _ (by decide)).trans (by
    rw [args]; simp (config := {decide := true}) only [Regs.get_set_ne])
  have p2 := clear_start_replay (c := c) (lowPC.trans (by rw [b.pc,BitVec.add_assoc]; rfl)) n.live
    ((p0.append p1).keeps_code (c.rights .wrapper) (b.code .wrapper))
  have z := clear_arguments low n.live
  have zPC : zero.rip = s.rip+71#64 := z.pc.trans (by rw [lowPC,BitVec.add_assoc]; rfl)
  have zDst : zero.regs.get .rcx = s.regs.get .rsp+240#64 := z.pointer.trans (congrArg (· + 240#64) lowSP)
  have zBase : zero.regs.get .rcx = (imagTemporary c.cpu).base := by rw [zDst,b.stack,imagTemporary_shape]
  have wrZero (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨true,zero.regs.get .rcx + BitVec.ofNat 64 (8 * i),8⟩ p) :
      canonical p = true ∧ c.authority.writable p := by
    rw [zBase] at h
    exact c.writeStack p (imagTemporary_inside c (word_in (imagTemporary_valid c) rfl i fits true p h))
  have p3 := clear_replay (zPC.trans (by rw [b.pc,BitVec.add_assoc]; rfl))
    ((p0.append (p1.append p2)).keeps_code (c.rights .wrapper) (b.code .wrapper)) (c.rights .wrapper)
    z.live z.count wrZero 6 (by decide)
  have last : Cleared zero out 6 := cleared_many zero z.live z.count 6
  have preserved (r : GPR) (a : r ≠ .rax) (d : r ≠ .rcx) (e : r ≠ .rdx) :
      out.regs.get r = s.regs.get r := by
    refine (last.stable r d).trans ((z.stable r a d).trans ((n.stable r a).trans ?_))
    rw [args,Regs.get_set_ne _ _ _ _ e.symm,Regs.get_set_ne _ _ _ _ d.symm]
  have all := p0.append (p1.append (p2.append p3))
  refine ⟨?_,⟨last.pc.trans (by rw [zPC,b.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl),
    (preserved _ (by decide) (by decide) (by decide)).trans b.stack,
    (preserved _ (by decide) (by decide) (by decide)).trans b.result,
    (preserved _ (by decide) (by decide) (by decide)).trans b.point,
    (preserved _ (by decide) (by decide) (by decide)).trans b.mask,last.live,
    fun i => all.keeps_code (c.rights i) (b.code i)⟩,?_,?_⟩
  · change LinkedReplay (wrapper base) c.authority s (normalizeTrace s) out
    change _ at p1
    rw [show begin.rip = _ from beginPC,dst,src] at p1
    rw [zPC,zDst] at p3
    have setupZeros : localTrace zeroArgs low =
        [(s.rip+61#64,moveAddress .rcx .rsp 240#64 8,[]),(s.rip+69#64,clearLo .rax,[])] := by
      simp only [zeroArgs,localTrace]
      rw [show step (moveAddress .rcx .rsp 240#64 8) low = _ from
        Crypto.BlsFp2Neg.X86_64.lea_reg low .rcx .rsp 240#64 8 n.live]
      rw [show low.rip = _ from lowPC]
      simp [moveAddress,clearLo,Crypto.Poly1305.X86_64.localAccesses,
        Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,BitVec.add_assoc]
    rw [setupZeros] at p2
    simpa only [normalizeTrace,List.append_assoc] using p0.append (p1.append (p2.append p3))
  · have m := n.memory
    have beginMem := congrArg Cpu.mem (normal_arguments s b.live)
    rw [dstBase,srcBase,beginMem] at m
    exact m
  · have m := last.memory
    rw [zBase,z.mem] at m
    exact m

end Crypto.BlsPsi.X86_64.ADX
