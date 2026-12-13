import Proofs.BlsPsi.X86ADXSelectionTrace
import Proofs.BlsPsi.X86ADXMulWindows

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2 (finiteMask)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (move_reg)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (copiedRegion)

private def moveRegister (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src),3⟩
private def selectLimit : Instr := ⟨.mov .d (.reg .rcx) (.imm 36#64),5⟩
def selectArguments : List Instr :=
  [moveRegister .rsi .rbp,moveRegister .rdi .rsp,moveRegister .r8 .rbx,selectLimit]

theorem select_arguments_checked : checkPacket 538 selectArguments = true := by decide +kernel

theorem select_arguments (s : Cpu) (live : s.ms = none) :
    execute selectArguments s = {s with
      regs := (((s.regs.set .rsi (s.regs.get .rbp)).set .rdi (s.regs.get .rsp)).set .r8 (s.regs.get .rbx)).set .rcx 36#64
      rip := s.rip+14#64} := by
  change step selectLimit
    (step (moveRegister .r8 .rbx) (step (moveRegister .rdi .rsp) (step (moveRegister .rsi .rbp) s))) = _
  rw [show step (moveRegister .rsi .rbp) s = _ from move_reg s .rsi .rbp 3 live]
  rw [show step (moveRegister .rdi .rsp) _ = _ from move_reg _ .rdi .rsp 3 (by exact live)]
  rw [show step (moveRegister .r8 .rbx) _ = _ from move_reg _ .r8 .rbx 3 (by exact live)]
  rw [selectLimit,step_mov_reg_imm .d .rcx 36#64 (by exact live)]
  simp (config := {decide := true}) [Value.writeView,Value.trunc,Regs.get_set_ne,BitVec.add_assoc]
  rfl


structure BeforeSelect {base : Val} (c : Invocation base) (s : Cpu) (finite : Bool) : Prop where
  pc : s.rip = base+538#64
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  result : s.regs.get .rbx = c.cpu.regs.get .rsi
  point : s.regs.get .rbp = c.cpu.regs.get .rdi
  mask : s.regs.get .r13 = finiteMask finite
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

structure SelectionEntry {base : Val} (c : Invocation base) (s : Cpu) (finite : Bool) : Prop where
  pc : s.rip = base+552#64
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  result : s.regs.get .r8 = (resultArea c.cpu).base
  old : s.regs.get .rsi = (pointArea c.cpu).base
  new : s.regs.get .rdi = (scratch c.cpu).base
  mask : s.regs.get .r13 = finiteMask finite
  count : s.regs.get .rcx = 36#64
  live : s.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) s

theorem selection_entry {base : Val} {c : Invocation base} {s : Cpu} {finite : Bool}
    (b : BeforeSelect c s finite) :
    LinkedReplay (wrapper base) c.authority s (localTrace selectArguments s) (execute selectArguments s) ∧
      SelectionEntry c (execute selectArguments s) finite := by
  let t := execute selectArguments s
  have shape : t = _ := select_arguments s b.live
  have live : t.ms = none := (congrArg Cpu.ms shape).trans b.live
  dsimp only [t] at shape

  have run := walk_local select_arguments_checked (by decide +kernel) b.pc (b.code .wrapper) (c.rights .wrapper)
    ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩ live
  refine ⟨run,⟨?_,?_,?_,?_,?_,?_,?_,live,fun i => run.keeps_code (c.rights i) (b.code i)⟩⟩
  · rw [shape]; change s.rip+14#64 = _; rw [b.pc,BitVec.add_assoc]; rfl
  · rw [shape]; simpa (config := {decide := true}) only [Regs.get_set_ne] using b.stack
  · rw [shape]; simpa (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same] using b.result
  · rw [shape]; simpa (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same] using b.point
  · rw [shape,scratch_shape]; simpa (config := {decide := true}) only [Regs.get_set_ne,Regs.get_set_same] using b.stack
  · rw [shape]; simpa (config := {decide := true}) only [Regs.get_set_ne] using b.mask
  · rw [shape,Regs.get_set_same]

theorem selection_regions {base : Val} {c : Invocation base} {s : Cpu} {finite : Bool}
    (e : SelectionEntry c s finite) : SelectionRegions s := by
  have dst : copiedRegion (s.regs.get .r8) 36 = resultArea c.cpu := by rw [e.result]; rfl
  have old : copiedRegion (s.regs.get .rsi) 36 = pointArea c.cpu := by rw [e.old]; rfl
  have src : copiedRegion (s.regs.get .rdi) 36 = scratch c.cpu := by rw [e.new]; rfl
  refine ⟨dst.symm ▸ c.resultValid,old.symm ▸ c.pointValid,src.symm ▸ scratch_valid c,?_,?_⟩
  · rw [dst,old]; exact c.resultPoint
  · rw [dst,src]; exact fun p h => c.resultStack p ⟨h.1,work_inside c h.2⟩

theorem selection_rights {base : Val} {c : Invocation base} {s : Cpu} {finite : Bool}
    (e : SelectionEntry c s finite) (i : Nat) (fits : i < 36) :
    WordAccess c.authority (s.regs.get .rsi+BitVec.ofNat 64 (8 * i))
      (s.regs.get .rdi+BitVec.ofNat 64 (8 * i)) (s.regs.get .r8+BitVec.ofNat 64 (8 * i)) := by
  have inside {r : Region} (valid : r.Valid) (extent : r.bytes = 288) (p : Val) (w : Bool)
      (h : DataByte ⟨w,r.base + BitVec.ofNat 64 (8 * i),8⟩ p) : r.Contains p := by
    obtain ⟨j,jRoom,rfl⟩ := h
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change j < 8 at jRoom; omega)
  rw [e.old,e.new,e.result]
  exact ⟨fun p h => c.readPoint p (inside c.pointValid rfl p false h),
    fun p h => c.readStack p (work_inside c (inside (scratch_valid c) rfl p false h)),
    fun p h => c.writeResult p (inside c.resultValid rfl p true h)⟩

end Crypto.BlsPsi.X86_64.ADX
