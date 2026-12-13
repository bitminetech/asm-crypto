import Proofs.BlsPsi2.X86ADXNormalSetup

namespace Crypto.BlsPsi2.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (DataGrants)

def lowZ (s : Cpu) : Region := regionSlice (pointArea s) 192 48
def highZ (s : Cpu) : Region := regionSlice (pointArea s) 240 48

def maskedOne (s : Cpu) := normMany (normalStart s) 6
def zeroed (s : Cpu) := zeroMany (clearStart (maskedOne s)) 6
def clearedStatus (s : Cpu) := step (clearLo .rax) (zeroed s)

def normalTailTrace (s : Cpu) :=
  localTrace normalizeArgs s ++ normalSchedule (normalStart s).rip (normalStart s |>.regs.get .rdx)
    (normalStart s |>.regs.get .rcx) 6 ++ localTrace zeroArgs (maskedOne s) ++
    clearSchedule (clearStart (maskedOne s)).rip ((clearStart (maskedOne s)).regs.get .rcx) 6 ++
    localTrace [clearLo .rax] (zeroed s)

structure BeforeNormal {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  pc : s.rip = base+269#64
  point : s.regs.get .rbx = c.cpu.regs.get .rdi
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-248#64
  mask : s.regs.get .r12 = finiteMask (finite c.cpu)
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

theorem normal_ready {base : Val} {c : Invocation base} {s : Cpu} (b : BeforeSelect c true s) :
    BeforeNormal c (selectedCPU true s) := by
  have entry := select_entry b
  obtain ⟨walk,selected⟩ := select_stage b
  refine ⟨?_,selected.point.trans entry.point,selected.stack.trans entry.stack,selected.mask.trans entry.mask,
    selected.live,fun i => walk.keeps_code (c.rights i) (b.code i)⟩
  exact selected.pc.trans (by rw [if_pos rfl,entry.pc,BitVec.add_assoc]; rfl)

private theorem word_inside (a : Region) (valid : a.Valid) (i : Nat) (fits : 8 * i + 8 ≤ a.bytes)
    (p : Val) (w : Bool) (h : DataByte ⟨w,a.base+BitVec.ofNat 64 (8 * i),8⟩ p) : a.Contains p := by
  obtain ⟨j,byte,rfl⟩ := h
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change j < 8 at byte; omega)

private theorem word_write {base : Val} (c : Invocation base) (o : Nat) (within : o + 48 ≤ 288)
    (i : Nat) (fits : i < 6) (p : Val)
    (h : DataByte ⟨true,(regionSlice (pointArea c.cpu) o 48).base+BitVec.ofNat 64 (8 * i),8⟩ p) :
    canonical p = true ∧ c.authority.writable p := by
  have v := regionSlice_valid _ o 48 c.pointValid within
  have localHit := word_inside _ v i (by change 8 * i + 8 ≤ 48; omega) p true h
  exact c.writePoint p (regionSlice_inside _ _ _ c.pointValid within p localHit)

structure NormalEnd {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  path : LinkedReplay (wrapper base) c.authority s (normalTailTrace s) (clearedStatus s)
  pc : (clearedStatus s).rip = base+400#64
  sp : (clearedStatus s).regs.get .rsp = c.cpu.regs.get .rsp-248#64
  live : (clearedStatus s).ms = none
  status : (clearedStatus s).regs.get .rax = 0#64
  lowPC : (maskedOne s).rip = base+347#64
  lowLive : (maskedOne s).ms = none
  clearPC : (clearStart (maskedOne s)).rip = base+356#64
  clearDst : (clearStart (maskedOne s)).regs.get .rcx = (highZ c.cpu).base
  zeroedPC : (zeroed s).rip = base+398#64
  zeroedLive : (zeroed s).ms = none
  low : byteView (maskedOne s).mem = Crypto.HMACSHA256.ARM64.writeWords (byteView s.mem) (lowZ c.cpu).base
    (fun i => (byteView s.mem).read64 ((oneArea base).base+BitVec.ofNat 64 (8 * i)) &&& finiteMask (finite c.cpu)) 6
  high : byteView (clearedStatus s).mem = Crypto.HMACSHA256.ARM64.writeWords (byteView (maskedOne s).mem)
    (highZ c.cpu).base (fun _ => 0#64) 6

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem normal_tail {base : Val} {c : Invocation base} {s : Cpu} (b : BeforeNormal c s) :
    NormalEnd c s := by
  let n := normalStart s
  let low := maskedOne s
  let z := clearStart low
  let done := zeroed s
  have a := normal_arguments s b.live
  have nPC : n.rip = base+283#64 := a.1.pc.trans (by rw [b.pc,BitVec.add_assoc]; rfl)
  have nSrc : n.regs.get .rcx = (oneArea base).base := a.2.1.trans (by rw [b.pc,BitVec.add_assoc]; rfl)
  have nDst : n.regs.get .rdx = (lowZ c.cpu).base := a.2.2.trans (by rw [b.point]; rfl)
  have shapeDst : copiedRegion (n.regs.get .rdx) 6 = lowZ c.cpu := by rw [nDst]; rfl
  have shapeSrc : copiedRegion (n.regs.get .rcx) 6 = oneArea base := by rw [nSrc]; rfl
  have lowValid : (lowZ c.cpu).Valid :=
    regionSlice_valid _ _ _ c.pointValid (by change 192+48 ≤ 288; decide)
  have apart : (lowZ c.cpu).Disjoint (oneArea base) := by
    intro p h
    have inside := regionSlice_inside (pointArea c.cpu) 192 48 c.pointValid
      (by change 192+48 ≤ 288; decide) p h.1
    exact c.separated p (.inl inside) (.inr (.inl (.inr (.inl h.2))))
  have rd (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨false,n.regs.get .rcx+BitVec.ofNat 64 (8 * i),8⟩ p) : canonical p = true ∧ c.authority.readable p := by
    rw [nSrc] at h
    exact c.readConstants p (.inr (.inl (word_inside _ c.oneValid i (by change 8 * i+8 ≤ 48; omega) p false h)))
  have wr (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨true,n.regs.get .rdx+BitVec.ofNat 64 (8 * i),8⟩ p) : canonical p = true ∧ c.authority.writable p := by
    rw [nDst] at h
    exact word_write c 192 (by decide) i fits p h
  have start := normal_start_replay (c := c) b.pc b.live (b.code .wrapper)
  have text := start.keeps_code (c.rights .wrapper) (b.code .wrapper)
  have norms := normalize_replay nPC text (c.rights .wrapper) a.1.live (shapeDst.symm ▸ lowValid)
    (shapeSrc.symm ▸ c.oneValid) (by rw [shapeDst,shapeSrc]; exact apart) rd wr 6 (by decide)
  have post : Normalized n low 6 :=
    normalized_many n a.1.live (shapeDst.symm ▸ lowValid) (shapeSrc.symm ▸ c.oneValid)
      (by rw [shapeDst,shapeSrc]; exact apart) 6 (by decide)
  have lowPC : low.rip = base+347#64 := post.pc.trans (by rw [nPC,BitVec.add_assoc]; rfl)
  have lowPoint : low.regs.get .rbx = c.cpu.regs.get .rdi :=
    (post.stable _ (by decide)).trans (a.1.point.trans b.point)
  have lowStack : low.regs.get .rsp = c.cpu.regs.get .rsp-248#64 :=
    (post.stable _ (by decide)).trans (a.1.stack.trans b.stack)
  have toClear := clear_arguments low post.live
  have zPC : z.rip = base+356#64 := toClear.1.pc.trans (by rw [lowPC,BitVec.add_assoc]; rfl)
  have zDst : z.regs.get .rcx = (highZ c.cpu).base := toClear.2.2.trans (by rw [lowPoint]; rfl)
  have zWrite (i : Nat) (fits : i < 6) (p : Val) (h : DataByte
      ⟨true,z.regs.get .rcx+BitVec.ofNat 64 (8 * i),8⟩ p) : canonical p = true ∧ c.authority.writable p := by
    rw [zDst] at h
    exact word_write c 240 (by decide) i fits p h
  have zeroPrep := clear_start_replay (c := c) lowPC post.live (norms.keeps_code (c.rights .wrapper) text)
  have path := start.append (norms.append zeroPrep)
  have wiped := clear_replay zPC (path.keeps_code (c.rights .wrapper) (b.code .wrapper))
    (c.rights .wrapper) toClear.1.live toClear.2.1 zWrite 6 (by decide)
  have last : Cleared z done 6 := cleared_many z toClear.1.live toClear.2.1 6
  have endPC : done.rip = base+398#64 := last.pc.trans (by rw [zPC,BitVec.add_assoc]; rfl)
  have all := path.append wiped
  have finalCode : checkPacket 398 [clearLo .rax] = true := by decide +kernel
  have statusLive : (execute [clearLo .rax] done).ms = none := by
    change (step (clearLo .rax) done).ms = none
    rw [cleared done .rax last.live]
    exact last.live
  have finish := walk_local finalCode (by decide +kernel) endPC
    (all.keeps_code (c.rights .wrapper) (b.code .wrapper)) (c.rights .wrapper)
    (show DataGrants c.authority [clearLo .rax] done from ⟨⟨[],rfl,by simp⟩,trivial⟩) statusLive
  refine ⟨?_,?_,?_,statusLive,?_,lowPC,post.live,zPC,zDst,endPC,last.live,?_,?_⟩
  · simpa only [normalTailTrace,List.append_assoc,maskedOne,zeroed,clearedStatus] using all.append finish
  · unfold clearedStatus
    rw [cleared done .rax last.live,show (clearLo .rax).len = 2 from rfl]
    change done.rip+2#64 = _
    rw [endPC,BitVec.add_assoc]
    rfl
  · unfold clearedStatus
    rw [cleared done .rax last.live]
    simp (config := {decide := true}) only [Regs.get_set_ne]
    exact (last.stable _ (by decide)).trans (toClear.1.stack.trans lowStack)
  · unfold clearedStatus
    rw [cleared done .rax last.live,Regs.get_set_same]
  · have m := post.memory
    rw [nDst,nSrc,a.1.mask,b.mask,a.1.mem] at m
    exact m
  · have m := last.memory
    rw [zDst,toClear.1.mem] at m
    have same : (clearedStatus s).mem = done.mem := by
      unfold clearedStatus
      rw [cleared done .rax last.live]
    exact (congrArg byteView same).trans m

end Crypto.BlsPsi2.X86_64.ADX
