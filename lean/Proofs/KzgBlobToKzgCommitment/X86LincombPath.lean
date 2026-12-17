import Proofs.KzgBlobToKzgCommitment.X86Edges
import Proofs.KzgBlobToKzgCommitment.X86Arguments
import Proofs.KzgBlobToKzgCommitment.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.X86_64

variable {rom : Crypto.Baseline.Region → Prop}

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}


open Crypto.Kzg.Challenge.X86_64 (lea_q store_reg_q)
open Crypto.Poly1305.X86_64 (step_add_operand)
def allocateEvents (p : Val) : Trace :=
  [(p,⟨.lea .q .rdi {base := some .r14,disp := 131072},7⟩,[]),
   (p + 7#64,⟨.lea .q .rsi {base := some .rbx},3⟩,[]),
   (p + 10#64,Crypto.Poly1305.X86_64.move .rdx .r14,[]),
   (p + 13#64,⟨.mov .d (.reg .rcx) (.imm 4096),5⟩,[]),
   (p + 18#64,⟨.lea .q .r8 {base := some .r14,disp := 131216},7⟩,[])]

def headerEvents (p count work : Val) : Trace :=
  [(p,⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩,[⟨true,count,8⟩]),
   (p + 3#64,multiply,[]),
   (p + 7#64,⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩,[]),
   (p + 14#64,⟨.mov .q (.mem {base := some .r8,disp := 8}) (.reg .rcx),4⟩,[⟨true,work,8⟩])]

def argumentEvents (p : Val) : Trace :=
  [(p,Crypto.Poly1305.X86_64.move .r9 .rdi,[]),
   (p + 3#64,Crypto.Poly1305.X86_64.move .rdi .rsi,[]),
   (p + 6#64,Crypto.Poly1305.X86_64.move .rsi .rdx,[]),
   (p + 9#64,Crypto.Poly1305.X86_64.move .rdx .r8,[]),
   (p + 12#64,⟨.lea .q .rcx {base := some .r8,disp := 8},4⟩,[]),
   (p + 16#64,Crypto.Poly1305.X86_64.move .r8 .r9,[])]

def lincombTrace (base sp count work : Val) : Trace :=
  ((allocateEvents (base + 80#64) ++ headerEvents (base + 105#64) count work) ++
    argumentEvents (base + 123#64)) ++ [(base + 142#64,lincombCall,[⟨true,sp - 8#64,8⟩])]

theorem observe_allocate (u : Cpu) (live : u.ms = none) :
    observations allocate u = allocateEvents u.rip := by
  simp only [allocate,observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [lea_q _ .rdi _ _ _ live,lea_q _ .rsi _ _ _ (by exact live),move_effect _ .rdx .r14 (by exact live),
    step_mov_reg_imm _ _ _ (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

theorem observe_arguments (u : Cpu) (live : u.ms = none) :
    observations arguments u = argumentEvents u.rip := by
  simp only [arguments,observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [move_effect _ .r9 .rdi live,move_effect _ .rdi .rsi (by exact live),
    move_effect _ .rsi .rdx (by exact live), move_effect _ .rdx .r8 (by exact live),
    lea_q _ .rcx .r8 8 4 (by exact live)]
  simp only [BitVec.add_assoc]
  rfl

theorem observe_headers (s : Cpu) (live : s.ms = none) (n : s.regs.get .rcx = 4096#64) :
    observations headers s = headerEvents s.rip (s.regs.get .r8) (s.regs.get .r8 + 8#64) := by
  let u : Cpu := {s with mem := s.mem.writeSize .q (s.regs.get .r8) 4096#64, rip := s.rip + 3#64}
  have first : step ⟨.mov .q (.mem {base := some .r8}) (.reg .rcx),3⟩ s = u := by
    rw [store_reg_q s .r8 .rcx 0 3 live,n,show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  let v := step ⟨.bin .add .q (.reg .rcx) (.imm 37160),7⟩ (step multiply u)
  obtain ⟨regs,pc,mem,ok⟩ := shifted u live
  have mid : v.regs = s.regs.set .rcx 168232#64 ∧ v.mem = u.mem ∧
      v.rip = s.rip + 14#64 ∧ v.ms = none := by
    unfold v
    rw [step_add_operand _ _ _ _ ok rfl]
    simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
    simp (config := {decide := true}) [u,Regs.set_set_same,Regs.get_set_ne,
      Poly1305.addWord,n,live,BitVec.add_assoc]
    all_goals rfl
  have store (t : Cpu) (d : Val) (k : Nat) : (Crypto.HMACSHA256.X86_64.localAccesses t
      ⟨.mov .q (.mem {base := some .r8,disp := d}) (.reg .rcx),k⟩).getD [] =
      [⟨true,t.regs.get .r8 + d,8⟩] := by
    simp [Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes]
  simp only [headers,observations,Crypto.HMACSHA256.X86_64.rangeEvents,first]
  erw [store s 0 3,store v 8 4,mid.1,mid.2.2.1,pc]
  rw [show s.regs.get .r8 + 0 = s.regs.get .r8 from BitVec.add_zero _]
  simp (config := {decide := true}) only [Regs.get_set_ne,BitVec.add_zero,u,BitVec.add_assoc]
  rfl

theorem lincomb_trace (pc : u.rip = base + 80#64) (live : u.ms = none) :
    observations (prepareLincomb ++ [lincombCall]) u = lincombTrace base (u.regs.get .rsp)
      (u.regs.get .r14 + 131216#64) (u.regs.get .r14 + 131224#64) := by
  obtain ⟨r,_,site,_⟩ := prepare_lincomb_effect u live
  have after : observations [lincombCall] (execute prepareLincomb u) =
      [(base + 142#64,lincombCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    let t := execute prepareLincomb u
    change [(t.rip,lincombCall,[DataAccess.mk true (t.regs.get .rsp - 8#64) 8])] = _
    unfold t
    rw [site,r]
    simp (config := {decide := true}) [readyRegs,allocated,Regs.get_set_ne,pc,BitVec.add_assoc]
    all_goals rfl
  have count : (allocated u).regs.get .rcx = 4096#64 := by
    simp (config := {decide := true}) [allocated,Regs.get_set_ne]
  have h := header_effect u live
  rw [observations_append,after,prepareLincomb,observations_append,observations_append,
    execute_append,allocate_effect _ live,observe_allocate u live,
    observe_headers (allocated u) (by simp only [allocated,live]) count,observe_arguments _ h.2.2.2,h.2.2.1]
  simp (config := {decide := true}) only [pc,allocated,Regs.get_set_same,BitVec.add_assoc]
  rfl

theorem lincomb_path (h : Intact c u) (pc : u.rip = base + 80#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (ready : (buffers s size).Ready) (poly : u.regs.get .r14 = (buffers s size).poly.base)
    (endLive : (execute (prepareLincomb ++ [lincombCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (lincombTrace base (u.regs.get .rsp) (buffers s size).length.base (buffers s size).arena.base)
      (execute (prepareLincomb ++ [lincombCall]) u) := by
  have lengthPtr : u.regs.get .r14 + 131216#64 = (buffers s size).length.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.length,regionSlice,BitVec.add_assoc]
    rfl
  have arenaPtr : u.regs.get .r14 + 131224#64 = (buffers s size).arena.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.arena,regionSlice,BitVec.add_assoc]
    rfl
  have trace := lincomb_trace pc live
  rw [lengthPtr,arenaPtr] at trace
  rw [← trace]
  refine fragment_replay (lincomb_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [trace,lincombTrace] at seen
  simp only [allocateEvents,headerEvents,argumentEvents,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try solve | cases member
  · obtain rfl := List.mem_singleton.mp member
    have grant := region_data c.authority _ ready.length_valid true
      (fun p hit => c.writable p (.inr (.inl (ready.length_inside p hit)))) 0 8 (by change 0 + 8 ≤ 8;decide)
    simpa using grant
  · obtain rfl := List.mem_singleton.mp member
    have grant := region_data c.authority _ ready.arena_valid true
      (fun p hit => c.writable p (.inr (.inl (ready.arena_inside p hit)))) 0 8 (by change 0 + 8 ≤ 168232;decide)
    simpa using grant
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms lincomb_path
end Crypto.Kzg.BlobToKzgCommitment.X86_64
