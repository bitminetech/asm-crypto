import Proofs.KzgExtendedCells.X86Iteration

import Proofs.KzgFrPow.X86RoundGrants
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 15000
set_option maxRecDepth 65000

namespace Crypto.Kzg.ExtendedCells.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte savedReg ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)
open Crypto.Keccak256 (byteLength)


variable {profile : Profile} {base : Val} {s u : Cpu}

open Crypto.X86_64.FieldReplay (loaded)

theorem Invocation.reload (c : Invocation profile base s)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    loaded profile.bytes base u := by
  intro i hi
  have listed : codeRegion profile base ∈ fixedRegions profile base s := by simp [fixedRegions]
  have eq := fixed _ listed _ (caller_region_contains_offset _ (c.fixedValid _ listed) i hi)
  exact (congrArg UInt8.ofBitVec eq).trans (c.parentCode i hi)

open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Kzg.FrPow.X86_64 (region_data)
theorem frame_write {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) (off width : Nat)
    (fits : off + width ≤ 392) :
    DataPermitted c.authority ⟨true, (frame s).base + BitVec.ofNat 64 off, width⟩ :=
  region_data c.authority _ c.frame_valid true (fun p h => c.writable p (.inl h)) _ _ fits

theorem frame_shifted (sp : Val) (off : Nat) (inside : off ≤ 392) :
    sp - BitVec.ofNat 64 off = sp - 392#64 + BitVec.ofNat 64 (392 - off) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le (w := 64) 392 off (by omega) inside]
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, ← BitVec.add_assoc (-392#64), show -392#64 + 392#64 = 0#64 by decide +kernel,
    BitVec.zero_add]

theorem Invocation.wrapper_code {profile : Profile} {base : Val} {s : Cpu} (c : Invocation profile base s) :
    CodeAuthority profile.bytes base c.authority := ⟨c.parentExecute.code, c.parentExecute.separate⟩



def rootsEntry (base : Val) (u : Cpu) := {(rootsReady base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 70#64)
    regs := (rootsReady base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := rootsBase base}
def rootsTrace (base sp : Val) : List Event := [(base + 52#64,move .rdi .rbp,[]), (base + 55#64,move .rsi .rdi,[]), (base + 58#64,inputPointer .rdi x86RootsOrderDelta 58,[]), (base + 65#64,rootsCall,[⟨true, sp - 8#64,8⟩])]

theorem roots_site (pc : u.rip = base + 52#64) : (rootsReady base u).rip = base + 65#64 := by
  change u.rip + 13#64 = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem roots_trace (pc : u.rip = base + 52#64) (live : u.ms = none) :
    observations (prepareRoots ++ [rootsCall]) u = rootsTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_roots_effect base u pc live]
  have after : observations [rootsCall] (rootsReady base u) = [(base + 65#64,rootsCall,[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [((rootsReady base u).rip, rootsCall,[DataAccess.mk true ((rootsReady base u).regs.get .rsp - 8#64) 8])] = _
    rw [roots_site pc]
    simp (config := {decide := true}) [rootsReady,Regs.get_set_ne]
  rw [after,prepareRoots,rootsTrace]
  change [(u.rip, move .rdi .rbp, ([] : List DataAccess)),((step (move .rdi .rbp) u).rip, move .rsi .rdi, ([] : List DataAccess)),((step (move .rsi .rdi) (step (move .rdi .rbp) u)).rip, inputPointer .rdi x86RootsOrderDelta 58, ([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .rbp (by exact live)]
  rw [move_effect _ .rsi .rdi (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem roots_effect (pc : u.rip = base + 52#64) (live : u.ms = none)
    (target : canonical (rootsBase base) = true) :
    execute (prepareRoots ++ [rootsCall]) u = rootsEntry base u := by
  rw [execute_append,prepare_roots_effect base u pc live]
  change step (nearCall x86RootsDelta 65) (rootsReady base u) = _
  rw [call_effect _ 65 base _ (roots_site pc) live target]
  simp (config := {decide := true}) [rootsEntry,rootsReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem roots_path (c : Invocation profile base s) (pc : u.rip = base + 52#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (rootsBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (rootsTrace base (u.regs.get .rsp)) (rootsEntry base u) := by
  have endLive : (rootsEntry base u).ms = none := live
  have steps := roots_effect pc live target
  rw [← roots_trace pc live,← steps]
  refine fragment_replay (roots_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [roots_trace pc live,rootsTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

def fftEntry (profile : Profile) (base : Val) (u : Cpu) := {(fftReady profile base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 95#64)
    regs := (fftReady profile base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := fftBase base}
def fftTrace (profile : Profile) (base sp : Val) : List Event := [(base + 70#64,move .rdi .rbx,[]), (base + 73#64,inputPointer .rsi profile.reversalOrderDelta 73,[]), (base + 80#64,move .rdx .rbp,[]), (base + 83#64,inputPointer .rcx x86InverseDelta 83,[]), (base + 90#64,fftCall,[⟨true, sp - 8#64,8⟩])]

theorem fft_site (profile : Profile) (pc : u.rip = base + 70#64) : (fftReady profile base u).rip = base + 90#64 := by
  change u.rip + 20#64 = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem fft_trace (profile : Profile) (pc : u.rip = base + 70#64) (live : u.ms = none) :
    observations (prepareFft profile ++ [fftCall]) u = fftTrace profile base (u.regs.get .rsp) := by
  rw [observations_append,prepare_fft_effect profile base u pc live]
  have after : observations [fftCall] (fftReady profile base u) = [(base + 90#64,fftCall,[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [((fftReady profile base u).rip, fftCall,[DataAccess.mk true ((fftReady profile base u).regs.get .rsp - 8#64) 8])] = _
    rw [fft_site profile pc]
    simp (config := {decide := true}) [fftReady,Regs.get_set_ne]
  rw [after,prepareFft,fftTrace]
  change [(u.rip, move .rdi .rbx, ([] : List DataAccess)),((step (move .rdi .rbx) u).rip, inputPointer .rsi profile.reversalOrderDelta 73, ([] : List DataAccess)),((step (inputPointer .rsi profile.reversalOrderDelta 73) (step (move .rdi .rbx) u)).rip, move .rdx .rbp, ([] : List DataAccess)),((step (move .rdx .rbp) (step (inputPointer .rsi profile.reversalOrderDelta 73) (step (move .rdi .rbx) u))).rip, inputPointer .rcx x86InverseDelta 83, ([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc,BitVec.add_assoc];rfl) (by exact live)]
  rw [move_effect _ .rdx .rbp (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem fft_effect (profile : Profile) (pc : u.rip = base + 70#64) (live : u.ms = none)
    (target : canonical (fftBase base) = true) :
    execute (prepareFft profile ++ [fftCall]) u = fftEntry profile base u := by
  rw [execute_append,prepare_fft_effect profile base u pc live]
  change step (nearCall x86FftDelta 90) (fftReady profile base u) = _
  change canonical (inputAddress base x86FftDelta) = true at target
  have good : (fftReady profile base u).ms = none := by simp only [fftReady,live]
  rw [call_effect x86FftDelta 90 base (fftReady profile base u) (fft_site profile pc) good target]
  simp (config := {decide := true}) [fftEntry,fftReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem fft_path (c : Invocation profile base s) (pc : u.rip = base + 70#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (fftBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (fftTrace profile base (u.regs.get .rsp)) (fftEntry profile base u) := by
  have endLive : (fftEntry profile base u).ms = none := by simp only [fftEntry,fftReady,live]
  have steps := fft_effect profile pc live target
  rw [← fft_trace profile pc live,← steps]
  refine fragment_replay (fft_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [fft_trace profile pc live,fftTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

def reversalEntry (profile : Profile) (base : Val) (u : Cpu) := {(reversalReady profile base u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 117#64)
    regs := (reversalReady profile base u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := reversalBase profile base}
def reversalTrace (profile : Profile) (base sp : Val) : List Event := [(base + 95#64,move .rdi .rbx,[]), (base + 98#64,inputPointer .rsi profile.reversalOrderDelta 98,[]), (base + 105#64,inputPointer .rdx profile.reversalStrideDelta 105,[]), (base + 112#64,reversalCall profile,[⟨true, sp - 8#64,8⟩])]

theorem reversal_site (profile : Profile) (pc : u.rip = base + 95#64) : (reversalReady profile base u).rip = base + 112#64 := by
  change u.rip + 17#64 = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem reversal_trace (profile : Profile) (pc : u.rip = base + 95#64) (live : u.ms = none) :
    observations (prepareReversal profile ++ [reversalCall profile]) u = reversalTrace profile base (u.regs.get .rsp) := by
  rw [observations_append,prepare_reversal_effect profile base u pc live]
  have after : observations [reversalCall profile] (reversalReady profile base u) = [(base + 112#64,reversalCall profile,[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [((reversalReady profile base u).rip, reversalCall profile,[DataAccess.mk true ((reversalReady profile base u).regs.get .rsp - 8#64) 8])] = _
    rw [reversal_site profile pc]
    simp (config := {decide := true}) [reversalReady,Regs.get_set_ne]
  rw [after,prepareReversal,reversalTrace]
  change [(u.rip, move .rdi .rbx, ([] : List DataAccess)),((step (move .rdi .rbx) u).rip, inputPointer .rsi profile.reversalOrderDelta 98, ([] : List DataAccess)),((step (inputPointer .rsi profile.reversalOrderDelta 98) (step (move .rdi .rbx) u)).rip, inputPointer .rdx profile.reversalStrideDelta 105, ([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  rw [input_pointer_effect .rsi base _ _ _ (by simp only [pc,BitVec.add_assoc];rfl) (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem reversal_effect (profile : Profile) (pc : u.rip = base + 95#64) (live : u.ms = none)
    (target : canonical (reversalBase profile base) = true) :
    execute (prepareReversal profile ++ [reversalCall profile]) u = reversalEntry profile base u := by
  rw [execute_append,prepare_reversal_effect profile base u pc live]
  change step (nearCall profile.reversalDelta 112) (reversalReady profile base u) = _
  rw [call_effect _ 112 base _ (reversal_site profile pc) live target]
  simp (config := {decide := true}) [reversalEntry,reversalReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem reversal_path (c : Invocation profile base s) (pc : u.rip = base + 95#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (reversalBase profile base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (reversalTrace profile base (u.regs.get .rsp)) (reversalEntry profile base u) := by
  have endLive : (reversalEntry profile base u).ms = none := live
  have steps := reversal_effect profile pc live target
  rw [← reversal_trace profile pc live,← steps]
  refine fragment_replay (reversal_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [reversal_trace profile pc live,reversalTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

def encodeEntry (base : Val) (u : Cpu) := {(encodeReady u) with
    mem := u.mem.writeSize .q (u.regs.get .rsp - 8#64) (base + 134#64)
    regs := (encodeReady u).regs.set .rsp (u.regs.get .rsp - 8#64)
    rip := encodeBase base}
def encodeTrace (base sp : Val) : List Event := [(base + 123#64,move .rdi .rbx,[]), (base + 126#64,move .rsi .r12,[]), (base + 129#64,encodeCall,[⟨true, sp - 8#64,8⟩])]

theorem encode_site (pc : u.rip = base + 123#64) : (encodeReady u).rip = base + 129#64 := by
  change u.rip + 6#64 = _
  rw [pc,BitVec.add_assoc]
  rfl

theorem encode_trace (pc : u.rip = base + 123#64) (live : u.ms = none) :
    observations (prepareEncode ++ [encodeCall]) u = encodeTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_encode_effect u live]
  have after : observations [encodeCall] (encodeReady u) = [(base + 129#64,encodeCall,[⟨true, u.regs.get .rsp - 8#64,8⟩])] := by
    change [((encodeReady u).rip, encodeCall,[DataAccess.mk true ((encodeReady u).regs.get .rsp - 8#64) 8])] = _
    rw [encode_site pc]
    simp (config := {decide := true}) [encodeReady,Regs.get_set_ne]
  rw [after,prepareEncode,encodeTrace]
  change [(u.rip, move .rdi .rbx, ([] : List DataAccess)),((step (move .rdi .rbx) u).rip, move .rsi .r12, ([] : List DataAccess))] ++ _ = _
  rw [move_effect _ .rdi .rbx (by exact live)]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem encode_effect (pc : u.rip = base + 123#64) (live : u.ms = none)
    (target : canonical (encodeBase base) = true) :
    execute (prepareEncode ++ [encodeCall]) u = encodeEntry base u := by
  rw [execute_append,prepare_encode_effect u live]
  change step (nearCall x86EncodeDelta 129) (encodeReady u) = _
  rw [call_effect _ 129 base _ (encode_site pc) live target]
  simp (config := {decide := true}) [encodeEntry,encodeReady,Regs.get_set_ne,pc,BitVec.add_assoc]
  all_goals rfl

theorem encode_path (c : Invocation profile base s) (pc : u.rip = base + 123#64) (live : u.ms = none)
    (stack : u.regs.get .rsp = s.regs.get .rsp - 56#64) (target : canonical (encodeBase base) = true)
    (fixed : ∀ r ∈ fixedRegions profile base s, ∀ p, r.Contains p → u.mem.read p = s.mem.read p) :
    LinkedReplay (family profile base) c.authority u (encodeTrace base (u.regs.get .rsp)) (encodeEntry base u) := by
  have endLive : (encodeEntry base u).ms = none := live
  have steps := encode_effect pc live target
  rw [← encode_trace pc live,← steps]
  refine fragment_replay (encode_checked profile) pc (c.reload (u := u) fixed) c.wrapper_code ?_
    ((congrArg Cpu.ms steps).trans endLive)
  intro e seen a member
  rw [encode_trace pc live,encodeTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [stack, BitVec.sub_sub]
    change DataPermitted c.authority ⟨true, s.regs.get .rsp - 64#64, 8⟩
    rw [show s.regs.get .rsp - 64#64 = (frame s).base + 328#64 from frame_shifted _ 64 (by decide)]
    exact frame_write c 328 8 (by decide)

end Crypto.Kzg.ExtendedCells.X86_64
