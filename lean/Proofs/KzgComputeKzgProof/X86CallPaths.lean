import Proofs.KzgComputeKzgProof.X86Edges
import Proofs.KzgComputeKzgProof.X86Arguments
import Proofs.KzgComputeKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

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

def decodeTrace (base sp : Val) : Trace := [(base + 85#64,⟨.lea .q .rsi {base := some .r13,disp := 131072},7⟩,[]),
  (base + 92#64,Crypto.Poly1305.X86_64.move .rdi .r12,[]),
  (base + 95#64,decodeCall,[⟨true,sp - 8#64,8⟩])]

theorem decode_trace (pc : u.rip = base + 85#64) (live : u.ms = none) :
    observations (prepareDecode ++ [decodeCall]) u = decodeTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_decode_effect u live]
  have site : (decodeReady u).rip = base + 95#64 := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [decodeCall] (decodeReady u) =
      [(base + 95#64,decodeCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((decodeReady u).rip,decodeCall,[DataAccess.mk true ((decodeReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [decodeReady,Regs.get_set_ne]
  rw [after,prepareDecode,decodeTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ live]
  simp only [pc,BitVec.add_assoc]
  rfl

theorem decode_path (h : Intact c u) (pc : u.rip = base + 85#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareDecode ++ [decodeCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (decodeTrace base (u.regs.get .rsp))
      (execute (prepareDecode ++ [decodeCall]) u) := by
  rw [← decode_trace pc live]
  refine fragment_replay (decode_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [decode_trace pc live,decodeTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms decode_path

def openingTrace (base sp : Val) : Trace := [(base + 105#64,Crypto.Poly1305.X86_64.move .rdi .rbx,[]),
  (base + 108#64,Crypto.Poly1305.X86_64.move .rsi .r13,[]),
  (base + 111#64,⟨.lea .q .rdx {base := some .r13,disp := 131072},7⟩,[]),
  (base + 118#64,⟨.lea .q .rcx {base := some .r13,disp := 131280},7⟩,[]),
  (base + 125#64,⟨.lea .q .r8 {base := some .r13,disp := 131136},7⟩,[]),
  (base + 132#64,⟨.lea .q .r9 {base := some .r13,disp := 131104},7⟩,[]),
  (base + 139#64,openingCall,[⟨true,sp - 8#64,8⟩])]

theorem opening_trace (pc : u.rip = base + 105#64) (live : u.ms = none) :
    observations (prepareOpening ++ [openingCall]) u = openingTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_opening_effect u live]
  have site : (openingReady u).rip = base + 139#64 := by
    change u.rip + 34#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [openingCall] (openingReady u) =
      [(base + 139#64,openingCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((openingReady u).rip,openingCall,[DataAccess.mk true ((openingReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [openingReady,Regs.get_set_ne]
  rw [after,prepareOpening,openingTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [move_effect _ .rdi .rbx live,
    move_effect _ .rsi .r13 (by exact live),
    Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ (by exact live),
    Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ (by exact live),
    Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ (by exact live)]
  simp only [pc,BitVec.add_assoc]
  rfl

theorem opening_path (h : Intact c u) (pc : u.rip = base + 105#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareOpening ++ [openingCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (openingTrace base (u.regs.get .rsp))
      (execute (prepareOpening ++ [openingCall]) u) := by
  rw [← opening_trace pc live]
  refine fragment_replay (opening_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [opening_trace pc live,openingTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms opening_path

def compressTrace (base sp : Val) : Trace := [(base + 144#64,⟨.lea .q .rdi {base := some .r13,disp := 131136},7⟩,[]),
  (base + 151#64,⟨.lea .q .rsi {base := some .r14,disp := 0},3⟩,[]),
  (base + 154#64,compressCall,[⟨true,sp - 8#64,8⟩])]

theorem compress_trace (pc : u.rip = base + 144#64) (live : u.ms = none) :
    observations (prepareCompress ++ [compressCall]) u = compressTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_compress_effect u live]
  have site : (compressReady u).rip = base + 154#64 := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [compressCall] (compressReady u) =
      [(base + 154#64,compressCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((compressReady u).rip,compressCall,[DataAccess.mk true ((compressReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [compressReady,Regs.get_set_ne]
  rw [after,prepareCompress,compressTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ live]
  simp only [pc,BitVec.add_assoc]
  rfl

theorem compress_path (h : Intact c u) (pc : u.rip = base + 144#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareCompress ++ [compressCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (compressTrace base (u.regs.get .rsp))
      (execute (prepareCompress ++ [compressCall]) u) := by
  rw [← compress_trace pc live]
  refine fragment_replay (compress_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [compress_trace pc live,compressTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms compress_path

def encodeTrace (base sp : Val) : Trace := [(base + 159#64,⟨.lea .q .rdi {base := some .r13,disp := 131104},7⟩,[]),
  (base + 166#64,⟨.lea .q .rsi {base := some .r15,disp := 0},3⟩,[]),
  (base + 169#64,encodeCall,[⟨true,sp - 8#64,8⟩])]

theorem encode_trace (pc : u.rip = base + 159#64) (live : u.ms = none) :
    observations (prepareEncode ++ [encodeCall]) u = encodeTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_encode_effect u live]
  have site : (encodeReady u).rip = base + 169#64 := by
    change u.rip + 10#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [encodeCall] (encodeReady u) =
      [(base + 169#64,encodeCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((encodeReady u).rip,encodeCall,[DataAccess.mk true ((encodeReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [encodeReady,Regs.get_set_ne]
  rw [after,prepareEncode,encodeTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [Crypto.Kzg.Challenge.X86_64.lea_q _ _ _ _ _ live]
  simp only [pc,BitVec.add_assoc]
  rfl

theorem encode_path (h : Intact c u) (pc : u.rip = base + 159#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareEncode ++ [encodeCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (encodeTrace base (u.regs.get .rsp))
      (execute (prepareEncode ++ [encodeCall]) u) := by
  rw [← encode_trace pc live]
  refine fragment_replay (encode_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [encode_trace pc live,encodeTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

#print axioms encode_path


end Crypto.Kzg.ComputeKzgProof.X86_64
