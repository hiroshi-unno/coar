; ModuleID = 'exit_while_waiting_terminates.c'
source_filename = "exit_while_waiting_terminates.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

%struct.anon = type { i16, i16 }

@m = dso_local global { { i32, i32, i32, i32, i32, { %struct.anon } } } zeroinitializer, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @waiter(ptr noundef %0) #0 !dbg !52 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !57, !DIExpression(), !58)
  %3 = call i32 @pthread_mutex_lock(ptr noundef @m) #2, !dbg !59
  %4 = call i32 @pthread_mutex_unlock(ptr noundef @m) #2, !dbg !60
  ret ptr null, !dbg !61
}

; Function Attrs: nounwind
declare i32 @pthread_mutex_lock(ptr noundef) #1

; Function Attrs: nounwind
declare i32 @pthread_mutex_unlock(ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !62 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !65, !DIExpression(), !68)
  %3 = call i32 @pthread_mutex_lock(ptr noundef @m) #2, !dbg !69
  %4 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @waiter, ptr noundef null) #2, !dbg !70
  ret i32 0, !dbg !71
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!43, !44, !45, !46, !47, !48, !49, !50}
!llvm.ident = !{!51}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "m", scope: !2, file: !3, line: 5, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "exit_while_waiting_terminates.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "9e7c26ba37bd6fb2e090e0e15129cb5f")
!4 = !{!0}
!5 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_mutex_t", file: !6, line: 72, baseType: !7)
!6 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!7 = distinct !DICompositeType(tag: DW_TAG_union_type, file: !6, line: 67, size: 192, elements: !8)
!8 = !{!9, !36, !41}
!9 = !DIDerivedType(tag: DW_TAG_member, name: "__data", scope: !7, file: !6, line: 69, baseType: !10, size: 192)
!10 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_mutex_s", file: !11, line: 22, size: 192, elements: !12)
!11 = !DIFile(filename: "/usr/include/bits/struct_mutex.h", directory: "", checksumkind: CSK_MD5, checksum: "6b075eca9ab0e2d761b2afc4ecfab776")
!12 = !{!13, !15, !17, !18, !19, !20}
!13 = !DIDerivedType(tag: DW_TAG_member, name: "__lock", scope: !10, file: !11, line: 24, baseType: !14, size: 32)
!14 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!15 = !DIDerivedType(tag: DW_TAG_member, name: "__count", scope: !10, file: !11, line: 25, baseType: !16, size: 32, offset: 32)
!16 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!17 = !DIDerivedType(tag: DW_TAG_member, name: "__owner", scope: !10, file: !11, line: 26, baseType: !14, size: 32, offset: 64)
!18 = !DIDerivedType(tag: DW_TAG_member, name: "__kind", scope: !10, file: !11, line: 32, baseType: !14, size: 32, offset: 96)
!19 = !DIDerivedType(tag: DW_TAG_member, name: "__nusers", scope: !10, file: !11, line: 39, baseType: !16, size: 32, offset: 128)
!20 = !DIDerivedType(tag: DW_TAG_member, scope: !10, file: !11, line: 40, baseType: !21, size: 32, offset: 160)
!21 = distinct !DICompositeType(tag: DW_TAG_union_type, scope: !10, file: !11, line: 40, size: 32, elements: !22)
!22 = !{!23, !29}
!23 = !DIDerivedType(tag: DW_TAG_member, name: "__elision_data", scope: !21, file: !11, line: 48, baseType: !24, size: 32)
!24 = distinct !DICompositeType(tag: DW_TAG_structure_type, scope: !21, file: !11, line: 42, size: 32, elements: !25)
!25 = !{!26, !28}
!26 = !DIDerivedType(tag: DW_TAG_member, name: "__espins", scope: !24, file: !11, line: 44, baseType: !27, size: 16)
!27 = !DIBasicType(name: "short", size: 16, encoding: DW_ATE_signed)
!28 = !DIDerivedType(tag: DW_TAG_member, name: "__eelision", scope: !24, file: !11, line: 45, baseType: !27, size: 16, offset: 16)
!29 = !DIDerivedType(tag: DW_TAG_member, name: "__list", scope: !21, file: !11, line: 49, baseType: !30, size: 32)
!30 = !DIDerivedType(tag: DW_TAG_typedef, name: "__pthread_slist_t", file: !31, line: 60, baseType: !32)
!31 = !DIFile(filename: "/usr/include/bits/thread-shared-types.h", directory: "", checksumkind: CSK_MD5, checksum: "b9a7199822bce372686baacd32a9f4f3")
!32 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_internal_slist", file: !31, line: 57, size: 32, elements: !33)
!33 = !{!34}
!34 = !DIDerivedType(tag: DW_TAG_member, name: "__next", scope: !32, file: !31, line: 59, baseType: !35, size: 32)
!35 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !32, size: 32)
!36 = !DIDerivedType(tag: DW_TAG_member, name: "__size", scope: !7, file: !6, line: 70, baseType: !37, size: 192)
!37 = !DICompositeType(tag: DW_TAG_array_type, baseType: !38, size: 192, elements: !39)
!38 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!39 = !{!40}
!40 = !DISubrange(count: 24)
!41 = !DIDerivedType(tag: DW_TAG_member, name: "__align", scope: !7, file: !6, line: 71, baseType: !42, size: 32)
!42 = !DIBasicType(name: "long", size: 32, encoding: DW_ATE_signed)
!43 = !{i32 1, !"NumRegisterParameters", i32 0}
!44 = !{i32 7, !"Dwarf Version", i32 5}
!45 = !{i32 2, !"Debug Info Version", i32 3}
!46 = !{i32 1, !"wchar_size", i32 4}
!47 = !{i32 8, !"PIC Level", i32 2}
!48 = !{i32 7, !"PIE Level", i32 2}
!49 = !{i32 7, !"uwtable", i32 2}
!50 = !{i32 7, !"frame-pointer", i32 2}
!51 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!52 = distinct !DISubprogram(name: "waiter", scope: !3, file: !3, line: 6, type: !53, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !56)
!53 = !DISubroutineType(types: !54)
!54 = !{!55, !55}
!55 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!56 = !{}
!57 = !DILocalVariable(name: "a", arg: 1, scope: !52, file: !3, line: 6, type: !55)
!58 = !DILocation(line: 6, column: 20, scope: !52)
!59 = !DILocation(line: 7, column: 3, scope: !52)
!60 = !DILocation(line: 8, column: 3, scope: !52)
!61 = !DILocation(line: 9, column: 3, scope: !52)
!62 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 11, type: !63, scopeLine: 11, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !56)
!63 = !DISubroutineType(types: !64)
!64 = !{!14}
!65 = !DILocalVariable(name: "t", scope: !62, file: !3, line: 12, type: !66)
!66 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !6, line: 27, baseType: !67)
!67 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!68 = !DILocation(line: 12, column: 13, scope: !62)
!69 = !DILocation(line: 13, column: 3, scope: !62)
!70 = !DILocation(line: 14, column: 3, scope: !62)
!71 = !DILocation(line: 15, column: 3, scope: !62)
