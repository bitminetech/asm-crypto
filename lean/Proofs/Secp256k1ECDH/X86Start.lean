import Proofs.Secp256k1ECDH.X86MulInvocation
namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Keccak256 (byteLength)
open ECDHImage.X86_64 (instructions)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (CodeAuthority localAccesses)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.P256.PointLoad.X86_64 (permits_write)

set_option maxRecDepth 23000
set_option maxHeartbeats 2000000

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Secp256k1.PointMul.X86_64 (saveCode)

structure LoadArgs (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 34#64
  input : t.regs.get .rbx = s.regs.get .rsi
  output : t.regs.get .rbp = s.regs.get .rdx
  peer : t.regs.get .rdi = s.regs.get .rdi
  target : t.regs.get .rsi = s.regs.get .rsp - 344#64 + 32#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  memory : t.mem = (framed s).mem
  live : t.ms = none

set_option linter.unusedSimpArgs false in
theorem load_args {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) :
    LoadArgs base s (pointed s) := by
  have f := framed_effect s c.live
  constructor <;> simp (config := {decide := true}) [pointed,pointerCode,
    execute,Crypto.Secp256k1.PointAffine.X86_64.move_state,
    Crypto.Secp256k1.PointAffine.X86_64.address_state,Crypto.Secp256k1.PointAffine.X86_64.withArgument,
    f.live,f.regs,f.pc,c.pc,Regs.get_set_ne,Regs.get_set_same,BitVec.add_assoc]

structure LoadStarted (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = liftBase base
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 39#64
  input : t.regs.get .rbx = s.regs.get .rsi
  output : t.regs.get .rbp = s.regs.get .rdx
  peer : t.regs.get .rdi = s.regs.get .rdi
  target : t.regs.get .rsi = s.regs.get .rsp - 344#64 + 32#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 352#64
  memory : t.mem = (framed s).mem.writeSize .q (s.regs.get .rsp - 352#64) (base + 39#64)
  live : t.ms = none

private theorem start_aux {base : Val} {s u : Cpu} (p : LoadArgs base s u)
    (ct : canonical (liftBase base) = true) : LoadStarted base s (step callLoad u) := by
  have ret : u.rip + 5#64 = base + 39#64 := by rw [p.pc,BitVec.add_assoc]; rfl
  have tgt : u.rip + 5#64 + 3753#64 = liftBase base := by rw [ret,BitVec.add_assoc]; rfl
  have sp : u.regs.get .rsp - 8 = s.regs.get .rsp - 352#64 := by rw [p.stack]; bv_omega
  rw [callLoad,step_call_rel _ p.live (tgt.symm ▸ ct),tgt,ret,sp,p.memory]
  constructor <;> simp (config := {decide := true}) [Regs.get_set_same,Regs.get_set_ne,
    Crypto.X86_64.read64_write64,p.live,p.input,p.output,p.peer,p.target]

theorem load_started {base : Val} {a : Authority} {s : Cpu}
    (c : Initial base a s) (place : Placement base a s) : LoadStarted base s (loadStart s) :=
  start_aux (load_args c) (place.canonicalCode _ (by decide))

def startEvents (s : Cpu) :=
  parentTrace openingCode s ++ [((pointed s).rip,callLoad,[⟨true,(pointed s).regs.get .rsp - 8#64,8⟩])]

theorem load_slot {base : Val} {a : Authority} {s t : Cpu} (c : Initial base a s)
    (sp : t.regs.get .rsp = s.regs.get .rsp - 344#64) :
    ∀ p, DataByte ⟨true, t.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p := by
  have addr : t.regs.get .rsp - 8#64 = (frame s).base + 912#64 := by
    rw [sp]
    change s.regs.get .rsp - 344#64 - 8#64 = s.regs.get .rsp - 1264#64 + 912#64
    bv_omega
  rw [addr]
  exact permits_write c.stackWrite 912 8 (by change 920 ≤ 1264; decide)

theorem start_replay {base : Val} {a : Authority} {s : Cpu} (c : Initial base a s) :
    LinkedReplay (family base) a s (startEvents s) (loadStart s) := by
  have p := load_args c
  have rights := c.executable .main
  have checked : checkFragment 0 openingCode = true := by decide +kernel
  have grants : DataGrants a openingCode s := by
    rw [openingCode,data_grants_append]
    exact ⟨save_grants c,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,
      ⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  have shape : execute openingCode s = pointed s := execute_append _ _ _
  have prior := fragment_replay checked (by simpa using c.pc) (c.code .main) rights grants
    (shape.symm ▸ p.live)
  rw [shape] at prior
  let t := pointed s
  have bytes : loaded instructions base t := prior.keeps_code ⟨rights.code,rights.separate⟩ (c.code .main)
  have parsed : decodeAt 34 = some callLoad := by decide +kernel
  have pc : t.rip = base + BitVec.ofNat 64 34 := p.pc
  have fetched := fetch_loaded bytes pc (by decide) parsed
  have obs : observes t callLoad = some [⟨true,t.regs.get .rsp - 8#64,8⟩] := rfl
  have access : PermittedAccesses a t callLoad [⟨true,t.regs.get .rsp - 8#64,8⟩] := by
    refine ⟨fetch_rights rights pc (by decide +kernel),?_⟩
    intro i got q inside
    obtain rfl := List.mem_singleton.mp got
    exact load_slot c p.stack q inside
  have ok : ParentForm callLoad := by
    apply ParentForm.ordinary (.directCall _ rfl) <;> intro _ _ impossible <;> cases impossible
  exact prior.append (LinkedReplay.step (family := family base) (r := Image.main) p.live
    fetched ok obs access (.nil _))

end Crypto.Secp256k1.ECDH.X86_64
