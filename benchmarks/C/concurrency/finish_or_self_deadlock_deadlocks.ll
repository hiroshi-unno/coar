; ModuleID = 'finish_or_self_deadlock_deadlocks.c'
source_filename = "finish_or_self_deadlock_deadlocks.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

%struct.anon = type { i16, i16 }

@m = dso_local global { { i32, i32, i32, i32, i32, { %struct.anon } } } zeroinitializer, align 4, !dbg !0

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @twice(ptr noundef %0) #0 !dbg !52 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !57, !DIExpression(), !58)
  %3 = call i32 @__VERIFIER_nondet_int(), !dbg !59
  %4 = icmp ne i32 %3, 0, !dbg !59
  br i1 %4, label %5, label %8, !dbg !61

5:                                                ; preds = %1
  %6 = call i32 @pthread_mutex_lock(ptr noundef @m) #3, !dbg !62
  %7 = call i32 @pthread_mutex_lock(ptr noundef @m) #3, !dbg !64
  br label %8, !dbg !65

8:                                                ; preds = %5, %1
  ret ptr null, !dbg !66
}

declare i32 @__VERIFIER_nondet_int() #1

; Function Attrs: nounwind
declare i32 @pthread_mutex_lock(ptr noundef) #2

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !67 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !70, !DIExpression(), !73)
  %3 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @twice, ptr noundef null) #3, !dbg !74
  %4 = load i32, ptr %2, align 4, !dbg !75
  %5 = call i32 @pthread_join(i32 noundef %4, ptr noundef null), !dbg !76
  ret i32 0, !dbg !77
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #2

declare i32 @pthread_join(i32 noundef, ptr noundef) #1

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!43, !44, !45, !46, !47, !48, !49, !50}
!llvm.ident = !{!51}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "m", scope: !2, file: !3, line: 6, type: !5, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "finish_or_self_deadlock_deadlocks.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "5af71b36f2544d39f743d5c2427dc32d")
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
!52 = distinct !DISubprogram(name: "twice", scope: !3, file: !3, line: 7, type: !53, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !56)
!53 = !DISubroutineType(types: !54)
!54 = !{!55, !55}
!55 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!56 = !{}
!57 = !DILocalVariable(name: "a", arg: 1, scope: !52, file: !3, line: 7, type: !55)
!58 = !DILocation(line: 7, column: 19, scope: !52)
!59 = !DILocation(line: 8, column: 7, scope: !60)
!60 = distinct !DILexicalBlock(scope: !52, file: !3, line: 8, column: 7)
!61 = !DILocation(line: 8, column: 7, scope: !52)
!62 = !DILocation(line: 9, column: 5, scope: !63)
!63 = distinct !DILexicalBlock(scope: !60, file: !3, line: 8, column: 32)
!64 = !DILocation(line: 10, column: 5, scope: !63)
!65 = !DILocation(line: 11, column: 3, scope: !63)
!66 = !DILocation(line: 12, column: 3, scope: !52)
!67 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 14, type: !68, scopeLine: 14, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !56)
!68 = !DISubroutineType(types: !69)
!69 = !{!14}
!70 = !DILocalVariable(name: "t", scope: !67, file: !3, line: 15, type: !71)
!71 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !6, line: 27, baseType: !72)
!72 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!73 = !DILocation(line: 15, column: 13, scope: !67)
!74 = !DILocation(line: 16, column: 3, scope: !67)
!75 = !DILocation(line: 17, column: 16, scope: !67)
!76 = !DILocation(line: 17, column: 3, scope: !67)
!77 = !DILocation(line: 18, column: 3, scope: !67)
