import Proofs.BlsFp12CyclotomicPow.X86ObservationPublic
import Proofs.BlsFp12CyclotomicPow.X86PositiveReplay
import Proofs.BlsFp12CyclotomicPow.X86ZeroReplay
import Proofs.BlsFp12CyclotomicPow.X86Return

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]
open X86
open Crypto.X86_64 (ScalarLeaf)
open Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter caller_enter_execution entered_caller_state enteredCaller loadWord saveWord execute_append scalarShape)
open Crypto.KzgBitReversal.X86_64 (saved move immediate)
open Crypto.BlsFp2Add.X86_64 (lea_reg)
open Crypto.AES128CTR.X86_64 (caller_enter_public caller_return_public PublicRegisters)

private theorem all_scalar (ops : List Instr) (checked : ops.all (fun i => (scalarShape i.op).isSome) = true) :
    ∀ i ∈ ops, ScalarLeaf i := by
  intro i member
  obtain ⟨⟨form, valid⟩, _⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp checked i member)
  exact ⟨form, valid⟩

private theorem capture_tail (u : Cpu) (live : u.ms = none) :
    observations [move .rbx .rdx, move .rbp .rdi, loadWord .r12 .rsi 0 3] u =
      [(u.rip, move .rbx .rdx, []), (u.rip + 3#64, move .rbp .rdi, []),
       (u.rip + 6#64, loadWord .r12 .rsi 0 3, [⟨false, u.regs.get .rsi, 8⟩])] := by
  simp only [observations]
  rw [move_eval _ .rbx .rdx live, move_eval _ .rbp .rdi (by exact live)]
  simp (config := {decide := true}) [moveState, observed, move, loadWord, fromReg,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get_set_ne, BitVec.add_assoc]

theorem capture_public {s t : Cpu} (same : SamePublic s t) (left : s.ms = none) (right : t.ms = none) :
    observations capture s = observations capture t := by
  have scalar := all_scalar (callerEnter 584#64 7) (by decide +kernel)
  have enter : observations (callerEnter 584#64 7) s = observations (callerEnter 584#64 7) t :=
    (scalar_bridge _ s scalar).trans ((caller_enter_public 584#64 7 same.pc same.stack left right).trans
      (scalar_bridge _ t scalar).symm)
  let front := callerEnter 584#64 7
  let moves := [move .rbx .rdx, move .rbp .rdi, loadWord .r12 .rsi 0 3]
  let u := enteredCaller s 584#64 7
  let v := enteredCaller t 584#64 7
  have sa := entered_caller_state s 584#64 7
  have sb := entered_caller_state t 584#64 7
  have pc : u.rip = v.rip := by dsimp only [u, v]; rw [sa.2.1, sb.2.1, same.pc]
  have addr : u.regs.get .rsi = v.regs.get .rsi := by
    dsimp only [u, v]
    rw [sa.2.2.1, sb.2.2.1]
    simpa (config := {decide := true}) [Regs.get_set_ne] using same.exponentPtr
  have tail : observations moves u = observations moves v := by
    unfold moves
    rw [capture_tail u (sa.1.trans left), capture_tail v (sb.1.trans right), pc, addr]
  rw [capture_partition, observations_append, observations_append]
  exact congrArg₂ List.append enter (by
    change observations moves (execute front s) = observations moves (execute front t)
    rw [show execute front s = u from caller_enter_execution s _ _ left,
        show execute front t = v from caller_enter_execution t _ _ right]
    exact tail)

theorem return_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (left : s.ms = none) (right : t.ms = none) : observations release s = observations release t := by
  rw [return_partition, observations, observations]
  obtain ⟨_,lu,su,_⟩ := clear_effect s left
  obtain ⟨_,lv,sv,_⟩ := clear_effect t right
  have next : (step clear s).rip = (step clear t).rip := by
    simp only [clear,Crypto.HMACSHA256.X86_64.xor_accumulator _ left,Crypto.HMACSHA256.X86_64.xor_accumulator _ right,Cpu.undefBit,pc]
  have scalar := all_scalar (Crypto.HMACSHA256.X86_64.returnCode 584#64 7) (by decide +kernel)
  rw [scalar_bridge _ _ scalar,scalar_bridge _ _ scalar,caller_return_public 584#64 7 next (su.trans (sp.trans sv.symm)) lu lv,pc]
  rfl

private theorem one_words_public (indices : List Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx)
    (dst : s.regs.get .rdx = t.regs.get .rdx) (base : s.regs.get .rbx = t.regs.get .rbx)
    (left : s.ms = none) (right : t.ms = none) :
    observations (indices.map copyOneWord).flatten s =
      observations (indices.map copyOneWord).flatten t ∧
    PublicRegisters [.rcx, .rdx, .rbx] (execute (indices.map copyOneWord).flatten s)
      (execute (indices.map copyOneWord).flatten t) := by
  induction indices generalizing s t with
  | nil =>
    refine ⟨rfl, ⟨pc, ?_⟩⟩
    intro r h
    simp at h
    rcases h with rfl | rfl | rfl
    · exact src
    · exact dst
    · exact base
  | cons n rest ih =>
    have pair : observations (copyOneWord n) s = observations (copyOneWord n) t := by
      simp only [copyOneWord, loadWord, saveWord, observations]
      rw [step_mov_reg_mem .q .rax _ left rfl, step_mov_reg_mem .q .rax _ right rfl]
      simp (config := {decide := true}) [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
        fromReg, Ea.addr, Ea.offset, Regs.get_set_ne, pc, src, dst]
    simp only [List.map_cons, List.flatten_cons, observations_append, execute_append]
    have u := copy_one_effect s n left
    have v := copy_one_effect t n right
    obtain ⟨trace, final⟩ := ih (s := execute (copyOneWord n) s) (t := execute (copyOneWord n) t)
      (by rw [u, v, pc]) (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using src)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using dst)
      (by rw [u, v]; simpa (config := {decide := true}) [Regs.get_set_ne] using base)
      (by rw [u]; exact left) (by rw [v]; exact right)
    exact ⟨congrArg₂ List.append pair trace, final⟩

private theorem zeros_public (n : Nat) {s t : Cpu}
    (pc : s.rip = t.rip) (dst : s.regs.get .rcx = t.regs.get .rcx)
    (left : s.ms = none) (right : t.ms = none) (za : s.regs.get .rax = 0#64) (zb : t.regs.get .rax = 0#64) :
    observations (List.replicate n zeroWord).flatten s =
      observations (List.replicate n zeroWord).flatten t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    have head : observations zeroWord s = observations zeroWord t := by
      simp only [zeroWord, saveWord, observations]
      rw [step_mov_mem_reg .q _ .rax left rfl, step_mov_mem_reg .q _ .rax right rfl]
      simp [observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset, pc, dst]
    have a := zero_word s left za
    have b := zero_word t right zb
    have body := ih (s := execute zeroWord s) (t := execute zeroWord t)
      (by rw [a, b, pc]) (by rw [a, b]; simpa using congrArg (· + 8#64) dst)
      (by rw [a]; exact left) (by rw [b]; exact right)
      (by rw [a]; simpa (config := {decide := true}) [Regs.get_set_ne] using za)
      (by rw [b]; simpa (config := {decide := true}) [Regs.get_set_ne] using zb)
    simpa only [List.replicate_succ, List.flatten_cons, observations_append] using congrArg₂ List.append head body

theorem zero_public {start other s t : Cpu} (same : SamePublic start other)
    (pc : s.rip = t.rip) (left : Running start s) (right : Running other t) :
    observations initZero s = observations initZero t := by
  have dst : s.regs.get .rbx = t.regs.get .rbx :=
    left.pointers.output.trans (same.result.trans right.pointers.output.symm)
  let first := execute zeroArgs s
  let second := execute zeroArgs t
  have h0 : observations zeroArgs s = observations zeroArgs t := by
    simp [observations, zeroArgs, outAddress, observed, Crypto.X86_64.dataAccesses, step, Cpu.stopped,
      Cpu.setReg, Cpu.setRip, left.live, right.live, pc]
  have ef1 := zero_args s left.live
  have ef2 := zero_args t right.live
  have l1 : first.ms = none := by change (execute zeroArgs s).ms = _; rw [ef1]; exact left.live
  have l2 : second.ms = none := by change (execute zeroArgs t).ms = _; rw [ef2]; exact right.live
  obtain ⟨copied, cursor⟩ := one_words_public (List.range 6) (s := first) (t := second)
    (by change (execute zeroArgs s).rip = (execute zeroArgs t).rip; rw [ef1, ef2, pc])
    (by change (execute zeroArgs s).regs.get .rcx = (execute zeroArgs t).regs.get .rcx; rw [ef1, ef2]; simp (config := {decide := true}) [Regs.get_set_ne, pc])
    (by change (execute zeroArgs s).regs.get .rdx = (execute zeroArgs t).regs.get .rdx; rw [ef1, ef2]; simp [dst])
    (by change (execute zeroArgs s).regs.get .rbx = (execute zeroArgs t).regs.get .rbx; rw [ef1, ef2]; simp (config := {decide := true}) [Regs.get_set_ne, dst])
    l1 l2
  let copies := ((List.range 6).map copyOneWord).flatten
  let u := execute copies first
  let v := execute copies second
  have uLive : u.ms = none := (copies_register first l1 6 .rbx (by decide)).1
  have vLive : v.ms = none := (copies_register second l2 6 .rbx (by decide)).1
  have head : observations zeroStart u = observations zeroStart v := by
    have eqPC : u.rip = v.rip := cursor.pc
    simp [observations, zeroStart, observed, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      step, Cpu.stopped, Cpu.setReg, Cpu.setRip, uLive, vLive, eqPC]
  have a := zero_start u uLive
  have b := zero_start v vLive
  have tail := zeros_public 66 (s := execute zeroStart u) (t := execute zeroStart v)
    (by rw [a.2.2.2.2, b.2.2.2.2, cursor.pc])
    (by rw [a.1, b.1, cursor.values .rbx (by simp)])
    a.2.2.2.1 b.2.2.2.1 a.2.1 b.2.1
  change observations (zeroArgs ++ (copies ++ (zeroStart ++ (List.replicate 66 zeroWord).flatten))) s =
    observations (zeroArgs ++ (copies ++ (zeroStart ++ (List.replicate 66 zeroWord).flatten))) t
  simp only [observations_append]
  exact congrArg₂ List.append h0 (congrArg₂ List.append copied (congrArg₂ List.append head tail))

end Crypto.BlsFp12CyclotomicPow.X86_64
