import Proofs.KzgComputeBlobKzgProof.X86HashArgs
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}

open Crypto.Kzg.Challenge.X86_64 (lea_q store_imm_q)

def hashTrace (base sp addr : Val) : Trace :=
  [(base + 106#64,⟨.lea .q .rcx {base := some .r13,disp := 131072},7⟩,[]),
   (base + 113#64,Crypto.Poly1305.X86_64.move .rdi .rbp,[]),
   (base + 116#64,Crypto.Poly1305.X86_64.move .rsi .r12,[]),
   (base + 119#64,⟨.lea .q .rdx {base := some .r13,disp := 131280},7⟩,[]),
   (base + 126#64,⟨.mov .q (.mem {base := some .rdx}) (.imm 131240),7⟩,[⟨true,addr,8⟩]),
   (base + 133#64,hashCall,[⟨true,sp - 8#64,8⟩])]

theorem hash_trace (pc : u.rip = base + 106#64) (live : u.ms = none) :
    observations (prepareHash ++ [hashCall]) u =
      hashTrace base (u.regs.get .rsp) (u.regs.get .r13 + 131280#64) := by
  rw [observations_append,prepare_hash_effect u live]
  have site : (hashReady u).rip = base + 133#64 := by
    change u.rip + 27#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [hashCall] (hashReady u) =
      [(base + 133#64,hashCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((hashReady u).rip,hashCall,[DataAccess.mk true ((hashReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [hashReady,Regs.get_set_ne]
  rw [after,prepareHash,hashTrace]
  simp only [observations,Crypto.HMACSHA256.X86_64.rangeEvents]
  rw [lea_q _ _ _ _ _ live,move_effect _ .rdi .rbp (by exact live),
    move_effect _ .rsi .r12 (by exact live),lea_q _ _ _ _ _ (by exact live)]
  simp only [pc,BitVec.add_assoc]
  have store (t : Cpu) : (Crypto.HMACSHA256.X86_64.localAccesses t
      ⟨.mov .q (.mem {base := some .rdx}) (.imm 131240),7⟩).getD [] =
      [⟨true,t.regs.get .rdx,8⟩] := by
    simp [Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes]
  rw [store]
  simp (config := {decide := true}) only [Regs.get_set_same,Regs.get_set_ne]
  all_goals rfl

theorem hash_path (h : Intact c u) (pc : u.rip = base + 106#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (ready : (buffers s size).Ready) (poly : u.regs.get .r13 = (buffers s size).poly.base)
    (endLive : (execute (prepareHash ++ [hashCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (hashTrace base (u.regs.get .rsp) (buffers s size).transcript.base)
      (execute (prepareHash ++ [hashCall]) u) := by
  have dest : u.regs.get .r13 + 131280#64 = (buffers s size).transcript.base := by
    rw [poly]
    simp only [Buffers.poly,Buffers.transcript,regionSlice,BitVec.add_assoc]
    rfl
  have trace := hash_trace pc live
  rw [dest] at trace
  rw [← trace]
  refine fragment_replay (hash_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [trace,hashTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try solve | cases member
  · obtain rfl := List.mem_singleton.mp member
    have grant := region_data c.authority _ ready.transcript_valid true
      (fun p hit => c.writable p (.inr (.inl (ready.transcript_inside p hit)))) 0 8 (by change 0 + 8 ≤ 131240;decide)
    simpa using grant
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
