; ModuleID = 'mutex_init_leaf_true.c'
source_filename = "mutex_init_leaf_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

%union.pthread_mutex_t = type { %struct.__pthread_mutex_s }
%struct.__pthread_mutex_s = type { i32, i32, i32, i32, i32, %union.anon }
%union.anon = type { %struct.__pthread_internal_slist }
%struct.__pthread_internal_slist = type { ptr }

@x = dso_local global i32 0, align 4, !dbg !0
@m = dso_local global %union.pthread_mutex_t zeroinitializer, align 4, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @inc(ptr noundef %0) #0 !dbg !54 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !59, !DIExpression(), !60)
  %3 = call i32 @pthread_mutex_lock(ptr noundef @m) #4, !dbg !61
  %4 = load i32, ptr @x, align 4, !dbg !62
  %5 = add nsw i32 %4, 1, !dbg !63
  store i32 %5, ptr @x, align 4, !dbg !64
  %6 = call i32 @pthread_mutex_unlock(ptr noundef @m) #4, !dbg !65
  ret ptr null, !dbg !66
}

; Function Attrs: nounwind
declare i32 @pthread_mutex_lock(ptr noundef) #1

; Function Attrs: nounwind
declare i32 @pthread_mutex_unlock(ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !67 {
  %1 = alloca i32, align 4
  %2 = alloca i32, align 4
  %3 = alloca i32, align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !70, !DIExpression(), !73)
    #dbg_declare(ptr %3, !74, !DIExpression(), !75)
  %4 = call i32 @pthread_mutex_init(ptr noundef @m, ptr noundef null) #5, !dbg !76
  %5 = call i32 @pthread_create(ptr noundef %2, ptr noundef null, ptr noundef @inc, ptr noundef null) #4, !dbg !77
  %6 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @inc, ptr noundef null) #4, !dbg !78
  %7 = load i32, ptr %2, align 4, !dbg !79
  %8 = call i32 @pthread_join(i32 noundef %7, ptr noundef null), !dbg !80
  %9 = load i32, ptr %3, align 4, !dbg !81
  %10 = call i32 @pthread_join(i32 noundef %9, ptr noundef null), !dbg !82
  %11 = call i32 @pthread_mutex_destroy(ptr noundef @m) #5, !dbg !83
  %12 = load i32, ptr @x, align 4, !dbg !84
  %13 = icmp ne i32 %12, 2, !dbg !86
  br i1 %13, label %14, label %15, !dbg !87

14:                                               ; preds = %0
  call void @reach_error(), !dbg !88
  br label %15, !dbg !88

15:                                               ; preds = %14, %0
  ret i32 0, !dbg !89
}

; Function Attrs: nocallback nounwind
declare i32 @pthread_mutex_init(ptr noundef, ptr noundef) #2

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #3

; Function Attrs: nocallback nounwind
declare i32 @pthread_mutex_destroy(ptr noundef) #2

declare void @reach_error() #3

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { nocallback nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #4 = { nounwind }
attributes #5 = { nocallback nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!45, !46, !47, !48, !49, !50, !51, !52}
!llvm.ident = !{!53}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 10, type: !16, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "mutex_init_leaf_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "d02dfd118a0c67e00aed69a46eb432e3")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "m", scope: !2, file: !3, line: 11, type: !7, isLocal: false, isDefinition: true)
!7 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_mutex_t", file: !8, line: 72, baseType: !9)
!8 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8a5acdbeec491eca11cf81cb1ef77ea7")
!9 = distinct !DICompositeType(tag: DW_TAG_union_type, file: !8, line: 67, size: 192, elements: !10)
!10 = !{!11, !38, !43}
!11 = !DIDerivedType(tag: DW_TAG_member, name: "__data", scope: !9, file: !8, line: 69, baseType: !12, size: 192)
!12 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_mutex_s", file: !13, line: 22, size: 192, elements: !14)
!13 = !DIFile(filename: "/usr/include/bits/struct_mutex.h", directory: "", checksumkind: CSK_MD5, checksum: "6b075eca9ab0e2d761b2afc4ecfab776")
!14 = !{!15, !17, !19, !20, !21, !22}
!15 = !DIDerivedType(tag: DW_TAG_member, name: "__lock", scope: !12, file: !13, line: 24, baseType: !16, size: 32)
!16 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!17 = !DIDerivedType(tag: DW_TAG_member, name: "__count", scope: !12, file: !13, line: 25, baseType: !18, size: 32, offset: 32)
!18 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!19 = !DIDerivedType(tag: DW_TAG_member, name: "__owner", scope: !12, file: !13, line: 26, baseType: !16, size: 32, offset: 64)
!20 = !DIDerivedType(tag: DW_TAG_member, name: "__kind", scope: !12, file: !13, line: 32, baseType: !16, size: 32, offset: 96)
!21 = !DIDerivedType(tag: DW_TAG_member, name: "__nusers", scope: !12, file: !13, line: 39, baseType: !18, size: 32, offset: 128)
!22 = !DIDerivedType(tag: DW_TAG_member, scope: !12, file: !13, line: 40, baseType: !23, size: 32, offset: 160)
!23 = distinct !DICompositeType(tag: DW_TAG_union_type, scope: !12, file: !13, line: 40, size: 32, elements: !24)
!24 = !{!25, !31}
!25 = !DIDerivedType(tag: DW_TAG_member, name: "__elision_data", scope: !23, file: !13, line: 48, baseType: !26, size: 32)
!26 = distinct !DICompositeType(tag: DW_TAG_structure_type, scope: !23, file: !13, line: 42, size: 32, elements: !27)
!27 = !{!28, !30}
!28 = !DIDerivedType(tag: DW_TAG_member, name: "__espins", scope: !26, file: !13, line: 44, baseType: !29, size: 16)
!29 = !DIBasicType(name: "short", size: 16, encoding: DW_ATE_signed)
!30 = !DIDerivedType(tag: DW_TAG_member, name: "__eelision", scope: !26, file: !13, line: 45, baseType: !29, size: 16, offset: 16)
!31 = !DIDerivedType(tag: DW_TAG_member, name: "__list", scope: !23, file: !13, line: 49, baseType: !32, size: 32)
!32 = !DIDerivedType(tag: DW_TAG_typedef, name: "__pthread_slist_t", file: !33, line: 60, baseType: !34)
!33 = !DIFile(filename: "/usr/include/bits/thread-shared-types.h", directory: "", checksumkind: CSK_MD5, checksum: "b9a7199822bce372686baacd32a9f4f3")
!34 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_internal_slist", file: !33, line: 57, size: 32, elements: !35)
!35 = !{!36}
!36 = !DIDerivedType(tag: DW_TAG_member, name: "__next", scope: !34, file: !33, line: 59, baseType: !37, size: 32)
!37 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !34, size: 32)
!38 = !DIDerivedType(tag: DW_TAG_member, name: "__size", scope: !9, file: !8, line: 70, baseType: !39, size: 192)
!39 = !DICompositeType(tag: DW_TAG_array_type, baseType: !40, size: 192, elements: !41)
!40 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!41 = !{!42}
!42 = !DISubrange(count: 24)
!43 = !DIDerivedType(tag: DW_TAG_member, name: "__align", scope: !9, file: !8, line: 71, baseType: !44, size: 32)
!44 = !DIBasicType(name: "long", size: 32, encoding: DW_ATE_signed)
!45 = !{i32 1, !"NumRegisterParameters", i32 0}
!46 = !{i32 7, !"Dwarf Version", i32 5}
!47 = !{i32 2, !"Debug Info Version", i32 3}
!48 = !{i32 1, !"wchar_size", i32 4}
!49 = !{i32 8, !"PIC Level", i32 2}
!50 = !{i32 7, !"PIE Level", i32 2}
!51 = !{i32 7, !"uwtable", i32 2}
!52 = !{i32 7, !"frame-pointer", i32 2}
!53 = !{!"Ubuntu clang version 19.1.1 (1ubuntu1~24.04.2)"}
!54 = distinct !DISubprogram(name: "inc", scope: !3, file: !3, line: 12, type: !55, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !58)
!55 = !DISubroutineType(types: !56)
!56 = !{!57, !57}
!57 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!58 = !{}
!59 = !DILocalVariable(name: "a", arg: 1, scope: !54, file: !3, line: 12, type: !57)
!60 = !DILocation(line: 12, column: 17, scope: !54)
!61 = !DILocation(line: 13, column: 3, scope: !54)
!62 = !DILocation(line: 14, column: 7, scope: !54)
!63 = !DILocation(line: 14, column: 9, scope: !54)
!64 = !DILocation(line: 14, column: 5, scope: !54)
!65 = !DILocation(line: 15, column: 3, scope: !54)
!66 = !DILocation(line: 16, column: 3, scope: !54)
!67 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 18, type: !68, scopeLine: 18, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !58)
!68 = !DISubroutineType(types: !69)
!69 = !{!16}
!70 = !DILocalVariable(name: "t1", scope: !67, file: !3, line: 19, type: !71)
!71 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !8, line: 27, baseType: !72)
!72 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!73 = !DILocation(line: 19, column: 13, scope: !67)
!74 = !DILocalVariable(name: "t2", scope: !67, file: !3, line: 19, type: !71)
!75 = !DILocation(line: 19, column: 17, scope: !67)
!76 = !DILocation(line: 20, column: 3, scope: !67)
!77 = !DILocation(line: 21, column: 3, scope: !67)
!78 = !DILocation(line: 22, column: 3, scope: !67)
!79 = !DILocation(line: 23, column: 16, scope: !67)
!80 = !DILocation(line: 23, column: 3, scope: !67)
!81 = !DILocation(line: 24, column: 16, scope: !67)
!82 = !DILocation(line: 24, column: 3, scope: !67)
!83 = !DILocation(line: 25, column: 3, scope: !67)
!84 = !DILocation(line: 26, column: 7, scope: !85)
!85 = distinct !DILexicalBlock(scope: !67, file: !3, line: 26, column: 7)
!86 = !DILocation(line: 26, column: 9, scope: !85)
!87 = !DILocation(line: 26, column: 7, scope: !67)
!88 = !DILocation(line: 26, column: 15, scope: !85)
!89 = !DILocation(line: 27, column: 3, scope: !67)
